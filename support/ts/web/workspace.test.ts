/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import type { Project } from "./project";
import { openMemoryFolder } from "./workspace-memory";
import {
  MemoryWorkspace,
  WorkspaceError,
  WorkspaceSession,
  readOnlyWorkspace,
  virtualWorkspace,
  workspaceErrorOf,
  workspaceMessage,
  type Workspace,
} from "./workspace";

function projectFixture(): Project {
  return {
    files: new Map([
      ["main.thm", { text: "Specification \"empty\".\n", kind: "abella" }],
      ["notes.md", { text: "# Notes\n", kind: "text" }],
    ]),
    entry: "main.thm",
    active: "main.thm",
  };
}

function writableWorkspace(project: Project): MemoryWorkspace {
  return new MemoryWorkspace("directory", "Folder", project, {
    write: true,
    remove: false,
    structural: false,
    refresh: false,
    commit: false,
    autoSave: false,
  });
}

test("memory workspace lists, reads, writes, and removes", async () => {
  const project = projectFixture();
  const workspace = virtualWorkspace(project);
  assert.deepEqual(
    (await workspace.entries()).map((entry) => entry.path).sort(),
    ["main.thm", "notes.md"]
  );
  assert.equal(await workspace.read("notes.md"), "# Notes\n");
  await workspace.write("notes.md", "# Changed\n");
  assert.equal(await workspace.read("notes.md"), "# Changed\n");
  await workspace.write("new.txt", "new\n");
  assert.equal(await workspace.read("new.txt"), "new\n");
  await workspace.remove?.("notes.md");
  await assert.rejects(
    () => workspace.read("notes.md"),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "not-found"
  );
});

test("read-only memory workspaces reject writes and removals", async () => {
  const project = projectFixture();
  const workspace = readOnlyWorkspace("memory", "Notes", project);
  await assert.rejects(
    () => workspace.write("main.thm", "x"),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "unsupported"
  );
  await assert.rejects(
    () => workspace.remove?.("main.thm") ?? Promise.resolve(),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "unsupported"
  );
  assert.equal(workspace.capabilities.write, false);
});

test("autosave workspaces keep dirty markers out of the sidebar", () => {
  const project = projectFixture();
  const persisted: string[] = [];
  const session = new WorkspaceSession(project, virtualWorkspace(project), {
    persist: (_project, workspace) => persisted.push(workspace.name),
  });
  session.markDirty("main.thm");
  assert.equal(session.hasDirty(), false);
  session.persistNow();
  assert.deepEqual(persisted, ["Virtual project"]);
  session.close();
});

test("explicit-save sessions track and clear dirty files", async () => {
  const project = projectFixture();
  const session = new WorkspaceSession(project, writableWorkspace(project), {
    persist: () => undefined,
  });
  project.files.get("main.thm")!.text += "% edit\n";
  project.files.get("notes.md")!.text += "edit\n";
  session.markDirty("main.thm");
  session.markDirty("notes.md");
  assert.deepEqual(session.dirtyPaths().sort(), ["main.thm", "notes.md"]);
  await session.save("main.thm", "Specification \"empty\".\n% saved\n");
  assert.equal(session.isDirty("main.thm"), false);
  assert.equal(session.isDirty("notes.md"), true);
  assert.match(project.files.get("main.thm")?.text ?? "", /% saved/);
  session.close();
});

test("save-all reports success, cancellation, and failures", async () => {
  const project = projectFixture();
  const workspace: Workspace = {
    kind: "directory",
    name: "Folder",
    capabilities: {
      write: true,
      remove: false,
      structural: false,
      refresh: false,
      commit: false,
      autoSave: false,
    },
    async entries() {
      return [];
    },
    async read() {
      return "";
    },
    async write(path: string) {
      if (path === "cancel.thm") {
        throw new WorkspaceError("cancelled", "cancelled");
      }
      if (path === "fail.thm") {
        throw new WorkspaceError("io", "disk full");
      }
    },
  };
  const session = new WorkspaceSession(project, workspace);
  project.files.get("main.thm")!.text += "% edit\n";
  session.markDirty("main.thm");
  session.markDirty("cancel.thm");
  session.markDirty("fail.thm");
  const report = await session.saveAll(
    session.dirtyPaths(),
    (path) => `text for ${path}`
  );
  assert.equal(report.saved, 1);
  assert.equal(report.cancelled, 1);
  assert.equal(report.failures.length, 1);
  assert.equal(report.failures[0].path, "fail.thm");
  assert.equal(session.isDirty("main.thm"), false);
  assert.equal(session.isDirty("cancel.thm"), true);
  assert.equal(session.isDirty("fail.thm"), true);
  session.close();
});

test("session commit clears dirty state after success", async () => {
  const project = projectFixture();
  const persisted: string[] = [];
  const workspace: Workspace = {
    kind: "github",
    name: "acme/demo@main",
    capabilities: {
      write: true,
      remove: false,
      structural: false,
      refresh: false,
      commit: true,
      autoSave: false,
    },
    async entries() {
      return [];
    },
    async read() {
      return "";
    },
    async write() {
      // The editor owns the in-memory text.
    },
    async commit(message: string) {
      return { status: "committed", revision: `rev-${message}` };
    },
  };
  const session = new WorkspaceSession(project, workspace, {
    persist: (_project, value) => persisted.push(value.name),
  });
  project.files.get("main.thm")!.text += "% edit\n";
  session.markDirty("main.thm");
  assert.equal(session.hasDirty(), true);
  const result = await session.commit("message");
  assert.deepEqual(result, { status: "committed", revision: "rev-message" });
  assert.equal(session.hasDirty(), false);
  assert.deepEqual(persisted, ["acme/demo@main"]);
  session.close();
});

test("workspace errors keep their codes and messages", () => {
  const error = new WorkspaceError("permission-denied", "nope", 401);
  assert.equal(workspaceMessage(error), "nope");
  assert.equal(workspaceErrorOf(error).code, "permission-denied");
  assert.equal(workspaceErrorOf(error).status, 401);
  assert.equal(workspaceErrorOf(new Error("io")).code, "io");
  assert.equal(workspaceErrorOf("text").code, "io");
});

function folderFile(path: string, text: string): File {
  const file = new File([text], path.split("/").pop() ?? "file.txt");
  Object.defineProperty(file, "webkitRelativePath", { value: path });
  return file;
}

test("memory folder strips its root and skips ignored paths", async () => {
  const opened = await openMemoryFolder([
    folderFile("project/main.thm", "Specification \"empty\".\n"),
    folderFile("project/notes.md", "# Notes\n"),
    folderFile("project/.git/config", "ignored"),
    folderFile("project/node_modules/pkg/index.js", "ignored"),
  ]);
  assert.deepEqual(
    [...opened.project.files.keys()].sort(),
    ["main.thm", "notes.md"]
  );
  assert.equal(opened.project.entry, undefined);
  assert.equal(opened.project.active, undefined);
  assert.equal(opened.workspace.name, "project");
  assert.equal(opened.workspace.capabilities.write, false);
  assert.equal(opened.workspace.capabilities.structural, false);
});

test("memory folder normalizes line endings", async () => {
  const opened = await openMemoryFolder([
    folderFile(
      "project/main.thm",
      "Kind nat type.\r\n\r\nType z nat.\r\n"
    ),
  ]);
  assert.equal(
    opened.project.files.get("main.thm")?.text,
    "Kind nat type.\n\nType z nat.\n"
  );
});

test("memory folder tolerates backslash separators", async () => {
  const opened = await openMemoryFolder([
    folderFile("project\\sub\\main.thm", "Specification \"x\".\n"),
  ]);
  assert.deepEqual([...opened.project.files.keys()], ["sub/main.thm"]);
});

test("memory folder opens without a theorem", async () => {
  const opened = await openMemoryFolder([
    folderFile("project/spec.sig", "sig spec.\n"),
    folderFile("project/README.md", "# Readme\n"),
  ]);
  assert.equal(opened.project.entry, undefined);
  assert.equal(opened.project.active, undefined);
  assert.deepEqual(
    [...opened.project.files.keys()].sort(),
    ["README.md", "spec.sig"]
  );
});

test("memory folder reads an explicit project.json entry", async () => {
  const opened = await openMemoryFolder([
    folderFile(
      "project/project.json",
      JSON.stringify({ entry: "main.thm", root: "other.thm" })
    ),
    folderFile("project/main.thm", "Specification \"main\".\n"),
    folderFile("project/notes.md", "# Notes\n"),
  ]);
  assert.equal(opened.project.entry, "main.thm");
  assert.equal(opened.project.active, "main.thm");
  assert.deepEqual(
    [...opened.project.files.keys()].sort(),
    ["main.thm", "notes.md"]
  );
});

test("structural helpers update the cached entry list in place", async () => {
  const project = projectFixture();
  const session = new WorkspaceSession(project, virtualWorkspace(project));
  await session.loadEntries();
  await session.createFile("sub/new.thm", "Theorem t : True.\n");
  assert.deepEqual(
    session.entries().map((entry) => entry.path).sort(),
    ["main.thm", "notes.md", "sub", "sub/new.thm"]
  );
  assert.equal(project.files.has("sub/new.thm"), true);

  await session.renameFiles([
    {
      from: "sub/new.thm",
      to: "sub/renamed.thm",
      text: "Theorem t : True.\n",
    },
  ]);
  assert.deepEqual(
    session.entries().map((entry) => entry.path).sort(),
    ["main.thm", "notes.md", "sub", "sub/renamed.thm"]
  );
  assert.equal(project.files.has("sub/new.thm"), false);
  assert.equal(project.files.has("sub/renamed.thm"), true);

  await session.removeFile("sub/renamed.thm");
  assert.deepEqual(
    session.entries().map((entry) => entry.path).sort(),
    ["main.thm", "notes.md", "sub"]
  );
  assert.equal(project.files.has("sub/renamed.thm"), false);
  session.close();
});

test("read-only workspaces reject structural helpers", async () => {
  const project = projectFixture();
  const session = new WorkspaceSession(
    project,
    readOnlyWorkspace("memory", "Notes", project)
  );
  await session.loadEntries();
  await assert.rejects(
    () => session.createFile("new.thm", ""),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "unsupported"
  );
  await assert.rejects(
    () => session.removeFile("main.thm"),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "unsupported"
  );
  await assert.rejects(
    () =>
      session.renameFiles([
        { from: "main.thm", to: "other.thm", text: "" },
      ]),
    (error: unknown) =>
      error instanceof WorkspaceError && error.code === "unsupported"
  );
});

test("memory entries derive from the openable project files", async () => {
  const project = projectFixture();
  const session = new WorkspaceSession(project, virtualWorkspace(project));
  const entries = await session.loadEntries();
  assert.deepEqual(
    entries.map((entry) => [entry.path, entry.kind, entry.openable]).sort(),
    [
      ["main.thm", "file", true],
      ["notes.md", "file", true],
    ]
  );
});

test("dirty state clears when edits return to the saved text", () => {
  const project = projectFixture();
  const session = new WorkspaceSession(project, writableWorkspace(project));
  const original = project.files.get("main.thm")!.text;
  project.files.get("main.thm")!.text = `${original}% edit\n`;
  session.markDirty("main.thm");
  assert.equal(session.isDirty("main.thm"), true);
  project.files.get("main.thm")!.text = original;
  session.markDirty("main.thm");
  assert.equal(session.isDirty("main.thm"), false);
  assert.equal(session.savedText("main.thm"), original);
  session.close();
});

test("new saved files become the clean baseline", async () => {
  const project = projectFixture();
  const session = new WorkspaceSession(project, virtualWorkspace(project));
  await session.loadEntries();
  await session.createFile("new.thm", "Theorem t : True.\n");
  assert.equal(session.isDirty("new.thm"), false);
  assert.equal(session.savedText("new.thm"), "Theorem t : True.\n");
  session.close();
});

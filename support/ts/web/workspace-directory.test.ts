/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import {
  isCandidateFile,
  isSkippedDirectory,
} from "./workspace-directory";
import { WorkspaceSession, workspaceMessage } from "./workspace";

test("keeps Abella and small text files", () => {
  for (const path of [
    "main.thm",
    "spec.sig",
    "spec.mod",
    "modules/List.thmod",
    "sub/Proof.THM",
    "README",
    "LICENSE",
    "NOTES.txt",
    "docs/guide.md",
    "notes.markdown",
  ]) {
    assert.equal(isCandidateFile(path), true, path);
  }
});

test("skips caches, binaries, manifests, and hidden files", () => {
  for (const path of [
    "main.thc",
    "main.thmodc",
    "logo.png",
    "project.json",
    "package.json",
    ".notes.txt",
    "archive.zip",
  ]) {
    assert.equal(isCandidateFile(path), false, path);
  }
});

test("skips build and hidden directories only", () => {
  for (const name of [".git", "node_modules", "_build", "dist"]) {
    assert.equal(isSkippedDirectory(name), true, name);
  }
  assert.equal(isSkippedDirectory("src"), false);
  assert.equal(isSkippedDirectory("examples"), false);
});

test("formats errors", () => {
  assert.equal(workspaceMessage(new Error("nope")), "nope");
  assert.equal(workspaceMessage("nope"), "nope");
});

import {
  MAX_FILE_BYTES,
  readDirectoryHandle,
  type DirectoryFileHandle,
  type DirectoryHandle,
} from "./workspace-directory";

class FakeFileHandle implements DirectoryFileHandle {
  readonly kind = "file" as const;
  data: string;
  modified = 1;

  constructor(readonly name: string, data: string) {
    this.data = data;
  }

  async getFile(): Promise<File> {
    return new File([this.data], this.name, {
      lastModified: this.modified,
    });
  }

  async createWritable(): Promise<{
    write(data: string): Promise<void>;
    close(): Promise<void>;
  }> {
    const file = this;
    return {
      async write(data: string) {
        file.data = data;
        file.modified++;
      },
      async close() {
        // The write is already applied.
      },
    };
  }
}

class FakeDirectory implements DirectoryHandle {
  readonly kind = "directory" as const;
  children = new Map<string, FakeDirectory | FakeFileHandle>();

  constructor(
    readonly name: string,
    entries: [string, FakeDirectory | FakeFileHandle][] = [],
    private readonly caseInsensitive = false
  ) {
    for (const [entryName, entry] of entries) {
      this.children.set(this.key(entryName), entry);
    }
  }

  private key(name: string): string {
    return this.caseInsensitive ? name.toLowerCase() : name;
  }

  async *entries(): AsyncIterableIterator<
    [string, DirectoryHandle | DirectoryFileHandle]
  > {
    for (const entry of this.children.values()) yield [entry.name, entry];
  }

  async getDirectoryHandle(
    name: string,
    options?: { create?: boolean }
  ): Promise<DirectoryHandle> {
    const existing = this.children.get(this.key(name));
    if (existing instanceof FakeDirectory) return existing;
    if (existing || !options?.create) {
      throw new Error(`Missing directory ${name}`);
    }
    const created = new FakeDirectory(name, [], this.caseInsensitive);
    this.children.set(this.key(name), created);
    return created;
  }

  async getFileHandle(
    name: string,
    options?: { create?: boolean }
  ): Promise<DirectoryFileHandle> {
    const existing = this.children.get(this.key(name));
    if (existing instanceof FakeFileHandle) return existing;
    if (existing || !options?.create) {
      throw new Error(`Missing file ${name}`);
    }
    const created = new FakeFileHandle(name, "");
    this.children.set(this.key(name), created);
    return created;
  }

  async removeEntry(name: string): Promise<void> {
    this.children.delete(this.key(name));
  }
}

function folderFixture(): FakeDirectory {
  return new FakeDirectory("project", [
    [
      "project.json",
      new FakeFileHandle(
        "project.json",
        JSON.stringify({ entry: "main.thm" })
      ),
    ],
    ["main.thm", new FakeFileHandle("main.thm", 'Specification "x".\n')],
    ["notes.md", new FakeFileHandle("notes.md", "# Notes\n")],
    ["logo.png", new FakeFileHandle("logo.png", "binary")],
    [".hidden", new FakeFileHandle(".hidden", "secret")],
    ["node_modules", new FakeDirectory("node_modules", [
      ["pkg.js", new FakeFileHandle("pkg.js", "ignored")],
    ])],
    ["empty", new FakeDirectory("empty")],
    [
      "big.thm",
      new FakeFileHandle("big.thm", "x".repeat(MAX_FILE_BYTES + 1)),
    ],
  ]);
}

test("a folder enumerates inert entries, skips hidden and ignored dirs", async () => {
  const handle = folderFixture();
  const opened = await readDirectoryHandle(handle, () => true);
  assert.equal(opened.project.entry, "main.thm");
  assert.deepEqual(
    [...opened.project.files.keys()].sort(),
    ["main.thm", "notes.md"]
  );
  const entries = await opened.workspace.entries();
  const byPath = new Map(entries.map((entry) => [entry.path, entry]));
  assert.equal(byPath.has(".hidden"), false);
  assert.equal(byPath.has("node_modules"), false);
  assert.equal(byPath.get("empty")?.kind, "directory");
  assert.equal(byPath.get("logo.png")?.openable, false);
  assert.equal(byPath.get("logo.png")?.reason, "unsupported");
  assert.equal(byPath.get("big.thm")?.openable, false);
  assert.equal(byPath.get("big.thm")?.reason, "too-large");
  assert.equal(byPath.get("main.thm")?.openable, true);
});

test("a folder without a theorem opens with no entry", async () => {
  const handle = new FakeDirectory("project", [
    ["notes.md", new FakeFileHandle("notes.md", "# Notes\n")],
    ["spec.sig", new FakeFileHandle("spec.sig", "sig spec.\n")],
  ]);
  const opened = await readDirectoryHandle(handle, () => true);
  assert.equal(opened.project.entry, undefined);
  assert.equal(opened.project.active, undefined);
});

test("a folder with theorems but no manifest opens with no entry", async () => {
  const handle = new FakeDirectory("project", [
    ["a.thm", new FakeFileHandle("a.thm", "Specification \"a\".\n")],
    ["main.thm", new FakeFileHandle("main.thm", "Specification \"m\".\n")],
  ]);
  const opened = await readDirectoryHandle(handle, () => true);
  assert.equal(opened.project.entry, undefined);
  assert.equal(opened.project.active, undefined);
});

test("folder writes create nested files and removes delete them", async () => {
  const handle = folderFixture();
  const opened = await readDirectoryHandle(handle, () => true);
  const workspace = opened.workspace;
  await workspace.write("sub/new.thm", "Theorem t : True.\n");
  assert.equal(opened.project.files.has("sub/new.thm"), true);
  assert.equal(
    (await workspace.entries()).some(
      (entry) => entry.path === "sub" && entry.kind === "directory"
    ),
    true
  );
  await workspace.remove("main.thm");
  assert.equal(opened.project.files.has("main.thm"), false);
  assert.equal(handle.children.has("main.thm"), false);
});

test("folder manifests read entry and ignore root", async () => {
  const withEntry = new FakeDirectory("project", [
    [
      "project.json",
      new FakeFileHandle(
        "project.json",
        JSON.stringify({ root: "a.thm", entry: "b.thm", extra: true })
      ),
    ],
    ["a.thm", new FakeFileHandle("a.thm", "Specification \"a\".\n")],
    ["b.thm", new FakeFileHandle("b.thm", "Specification \"b\".\n")],
  ]);
  const opened = await readDirectoryHandle(withEntry, () => true);
  assert.equal(opened.project.entry, "b.thm");
  assert.equal(opened.project.active, "b.thm");

  const legacy = new FakeDirectory("project", [
    [
      "project.json",
      new FakeFileHandle("project.json", JSON.stringify({ root: "b.thm" })),
    ],
    ["a.thm", new FakeFileHandle("a.thm", "Specification \"a\".\n")],
    ["b.thm", new FakeFileHandle("b.thm", "Specification \"b\".\n")],
  ]);
  const legacyOpened = await readDirectoryHandle(legacy, () => true);
  assert.equal(legacyOpened.project.entry, undefined);
  assert.equal(legacyOpened.project.active, undefined);
});

test("trees deeper than the cap report a truncated listing", async () => {
  let dir = new FakeDirectory("d9", [
    ["deep.thm", new FakeFileHandle("deep.thm", "Theorem t : true.\n")],
  ]);
  for (let depth = 8; depth >= 0; depth--) {
    dir = new FakeDirectory(`d${depth}`, [[`d${depth + 1}`, dir]]);
  }
  const opened = await readDirectoryHandle(dir, () => true);
  assert.equal(opened.listingTruncated, true);
  assert.equal(opened.project.files.has("d0/d1/d2/d3/d4/d5/d6/d7/d8/d9/deep.thm"), false);
});

test("case-only rename on a case-insensitive folder keeps the file", async () => {
  const file = new FakeFileHandle("foo.thm", "Specification \"x\".\n");
  const dir = new FakeDirectory("project", [["foo.thm", file]], true);
  const opened = await readDirectoryHandle(dir, () => true);
  const session = new WorkspaceSession(opened.project, opened.workspace);
  await session.renameFiles([
    { from: "foo.thm", to: "Foo.thm", text: "Theorem t : true.\n" },
  ]);
  // One on-disk file, updated in place, under the new spelling.
  assert.equal(dir.children.size, 1);
  assert.equal(file.data, "Theorem t : true.\n");
  assert.equal(opened.project.files.has("Foo.thm"), true);
  assert.equal(opened.project.files.has("foo.thm"), false);
  const entries = await opened.workspace.entries();
  assert.equal(entries.some((entry) => entry.path === "Foo.thm"), true);
  assert.equal(entries.some((entry) => entry.path === "foo.thm"), false);
});

test("a case-variant write on a case-sensitive folder creates a file", async () => {
  const file = new FakeFileHandle("foo.thm", "Specification \"x\".\n");
  const dir = new FakeDirectory("project", [["foo.thm", file]], false);
  const opened = await readDirectoryHandle(dir, () => true);
  await opened.workspace.write("Foo.thm", "Theorem t : true.\n");
  assert.equal(opened.project.files.has("foo.thm"), true);
  assert.equal(opened.project.files.has("Foo.thm"), true);
  assert.equal(dir.children.size, 2);
});

test("case-only rename on a case-sensitive folder replaces the file", async () => {
  const file = new FakeFileHandle("foo.thm", "Specification \"x\".\n");
  const dir = new FakeDirectory("project", [["foo.thm", file]], false);
  const opened = await readDirectoryHandle(dir, () => true);
  const session = new WorkspaceSession(opened.project, opened.workspace);
  await session.renameFiles([
    { from: "foo.thm", to: "Foo.thm", text: "Theorem t : true.\n" },
  ]);
  assert.equal(opened.project.files.has("Foo.thm"), true);
  assert.equal(opened.project.files.has("foo.thm"), false);
  assert.equal(dir.children.has("Foo.thm"), true);
  assert.equal(dir.children.has("foo.thm"), false);
});

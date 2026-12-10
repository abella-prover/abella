/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

import type { ProjectFile } from "./types";

export type FileKind = "abella" | "text";

export interface ProjectTextFile {
  text: string;
  kind: FileKind;
}

export interface Project {
  files: Map<string, ProjectTextFile>;
  entry?: string;
  active?: string;
  example?: string;
}

export const STORAGE_KEY = "abella.web.v1.project";

export function classify(path: string): FileKind {
  return /\.(thm|thmod|sig|mod)$/i.test(path) ? "abella" : "text";
}

export function isCheckable(path: string | undefined): boolean {
  return (
    path !== undefined &&
    (path.toLowerCase().endsWith(".thm") ||
      path.toLowerCase().endsWith(".thmod"))
  );
}

/**
 * CodeMirror only stores `\n` line breaks, so project text must use the
 * same convention or command offsets drift from editor offsets.
 */
export function normalizeNewlines(text: string): string {
  return text.replace(/\r\n?/g, "\n");
}

/**
 * Decode file bytes shipped by local tools.  UTF-8 (with or without
 * BOM) is the norm, but Windows editors and PowerShell redirection
 * commonly produce UTF-16LE/BE; `File.text()` would silently decode
 * those as UTF-8 garbage, so sniff the BOM here.
 */
export function decodeTextBytes(bytes: Uint8Array): string {
  let encoding = "utf-8";
  if (bytes.length >= 2 && bytes[0] === 0xff && bytes[1] === 0xfe) {
    encoding = "utf-16le";
  } else if (bytes.length >= 2 && bytes[0] === 0xfe && bytes[1] === 0xff) {
    encoding = "utf-16be";
  }
  return new TextDecoder(encoding).decode(bytes);
}

export async function readTextFile(file: File): Promise<string> {
  return decodeTextBytes(new Uint8Array(await file.arrayBuffer()));
}

export function sortPaths(paths: string[]): string[] {
  return [...paths].sort((a, b) => a.localeCompare(b));
}

export function abellaFiles(project: Project): ProjectFile[] {
  return [...project.files.entries()]
    .filter(([, file]) => file.kind === "abella")
    .map(([path, file]) => ({ path, contents: file.text }));
}

export function entryText(project: Project): string {
  return project.entry ? project.files.get(project.entry)?.text ?? "" : "";
}

export function setFileText(project: Project, path: string, text: string): void {
  const file = project.files.get(path);
  if (file) file.text = normalizeNewlines(text);
}

export function scratchProject(): Project {
  const files = new Map<string, ProjectTextFile>();
  files.set("empty.sig", { text: "sig empty.\n", kind: "abella" });
  files.set("empty.mod", { text: "module empty.\n", kind: "abella" });
  files.set("main.thm", {
    text: 'Specification "empty".\n',
    kind: "abella",
  });
  return { files, entry: "main.thm", active: "main.thm" };
}

export function projectFromBundle(
  bundle: unknown,
  id: string
): Project | undefined {
  const data = bundle as {
    examples?: { id: string; entry: string; files?: string[] }[];
    files?: Record<string, string>;
  };
  if (!data?.examples || !data.files) return undefined;
  const example = data.examples.find((entry) => entry.id === id);
  if (!example) return undefined;
  const files = new Map<string, ProjectTextFile>();
  const paths = example.files ?? Object.keys(data.files);
  for (const path of paths) {
    const text = data.files[path];
    if (typeof text === "string") {
      files.set(path, {
        text: normalizeNewlines(text),
        kind: classify(path),
      });
    }
  }
  if (typeof example.entry !== "string" || !files.has(example.entry)) {
    return undefined;
  }
  return {
    files,
    entry: isCheckable(example.entry) ? example.entry : undefined,
    active: example.entry,
    example: id,
  };
}

export interface ProjectManifest {
  version: 2;
  entry?: string;
  files: string[];
}

export function parseProjectManifest(text: string): ProjectManifest {
  let data: unknown;
  try {
    data = JSON.parse(text);
  } catch {
    throw new Error("The project manifest is not valid JSON.");
  }
  if (typeof data !== "object" || data === null || Array.isArray(data)) {
    throw new Error("The project manifest is not a JSON object.");
  }
  const record = data as Record<string, unknown>;
  if (record.version !== 2) {
    throw new Error(
      "This project manifest was written by an incompatible version of " +
        "Abella Web. Export it again from the current version."
    );
  }
  const files = record.files;
  if (!Array.isArray(files) || files.some((path) => typeof path !== "string")) {
    throw new Error("The project manifest is missing its file list.");
  }
  return {
    version: 2,
    entry: typeof record.entry === "string" ? record.entry : undefined,
    files,
  };
}

export interface WorkspaceDescriptor {
  kind: string;
  name: string;
}

interface SavedProject {
  version: 2;
  files: Record<string, string>;
  entry?: string;
  active?: string;
  example?: string;
  workspace?: WorkspaceDescriptor;
}

export interface LoadedProject {
  project: Project;
  workspace?: WorkspaceDescriptor;
}

export type ProjectLoadResult =
  | { status: "loaded"; project: Project; workspace?: WorkspaceDescriptor }
  | { status: "rejected"; message: string }
  | { status: "empty" };

export function explicitEntry(
  files: Map<string, ProjectTextFile>,
  candidate: unknown
): string | undefined {
  return typeof candidate === "string" &&
    isCheckable(candidate) &&
    files.has(candidate)
    ? candidate
    : undefined;
}

export function saveProject(
  project: Project,
  workspace?: WorkspaceDescriptor
): string | undefined {
  const data: SavedProject = {
    version: 2,
    files: Object.fromEntries(
      [...project.files.entries()].map(([path, file]) => [path, file.text])
    ),
    entry: project.entry,
    active: project.active,
    example: project.example,
    workspace,
  };
  try {
    localStorage.setItem(STORAGE_KEY, JSON.stringify(data));
    return undefined;
  } catch (error) {
    return `Could not save the project: ${String(error)}`;
  }
}

export function loadProjectRecord(): ProjectLoadResult {
  let raw: string | null = null;
  try {
    raw = localStorage.getItem(STORAGE_KEY);
  } catch {
    return { status: "empty" };
  }
  if (!raw) return { status: "empty" };
  try {
    const data = JSON.parse(raw) as Partial<SavedProject>;
    if (
      typeof data.files !== "object" ||
      data.files === null ||
      Array.isArray(data.files)
    ) {
      return { status: "rejected", message: "Unsupported project record." };
    }
    if (data.version !== 2) {
      return {
        status: "rejected",
        message:
          "The saved project uses an older format and was discarded. " +
          "Starting from scratch.",
      };
    }
    const files = new Map<string, ProjectTextFile>();
    for (const [path, text] of Object.entries(data.files)) {
      if (typeof text === "string") {
        files.set(path, {
          text: normalizeNewlines(text),
          kind: classify(path),
        });
      }
    }
    const entry = explicitEntry(files, data.entry);
    const active =
      typeof data.active === "string" && files.has(data.active)
        ? data.active
        : entry;
    return {
      status: "loaded",
      project: {
        files,
        entry,
        active,
        example: data.example,
      },
      workspace:
        data.workspace && typeof data.workspace.kind === "string"
          ? {
              kind: data.workspace.kind,
              name:
                typeof data.workspace.name === "string"
                  ? data.workspace.name
                  : "",
            }
          : undefined,
    };
  } catch {
    return { status: "rejected", message: "Unreadable project record." };
  }
}

export function loadProject(): Project | undefined {
  const result = loadProjectRecord();
  return result.status === "loaded" ? result.project : undefined;
}

export function clearSavedProject(): void {
  try {
    localStorage.removeItem(STORAGE_KEY);
  } catch {
    // ignore
  }
}

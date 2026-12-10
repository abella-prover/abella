/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

// Cross-platform replacement for the old `web:test` shell pipeline
// (`rm -rf ... && esbuild ... && node --test $(find ...)`), which
// relies on POSIX `rm` and command substitution and fails under
// `cmd.exe` on Windows.  Run with `node ./scripts/run-web-tests.mjs`.

import { readdirSync, rmSync, statSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync } from "node:child_process";
import { build } from "esbuild";

const supportRoot = fileURLToPath(new URL("../", import.meta.url));
const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const outdir = join(repoRoot, "web", ".test");

function collectTestEntries(dir, entries = []) {
  for (const name of readdirSync(dir)) {
    const path = join(dir, name);
    const stat = statSync(path);
    if (stat.isDirectory()) {
      collectTestEntries(path, entries);
    } else if (name.endsWith(".test.ts")) {
      entries.push(path);
    }
  }
  return entries;
}

function collectTestOutputs(dir, outputs = []) {
  for (const name of readdirSync(dir)) {
    const path = join(dir, name);
    const stat = statSync(path);
    if (stat.isDirectory()) {
      collectTestOutputs(path, outputs);
    } else if (name.endsWith(".test.js")) {
      outputs.push(path);
    }
  }
  return outputs;
}

rmSync(outdir, { recursive: true, force: true });

const tsRoot = join(supportRoot, "ts");
const entryPoints = collectTestEntries(tsRoot).sort();
if (entryPoints.length === 0) {
  console.error("No *.test.ts files found under support/ts.");
  process.exitCode = 1;
  process.exit(1);
}

await build({
  absWorkingDir: supportRoot,
  entryPoints,
  bundle: true,
  platform: "node",
  format: "cjs",
  outdir,
  logLevel: "warning",
});

const testFiles = collectTestOutputs(outdir).sort();
if (testFiles.length === 0) {
  console.error(`No *.test.js files found under ${outdir}.`);
  process.exitCode = 1;
  process.exit(1);
}

const result = spawnSync(process.execPath, ["--test", ...testFiles], {
  stdio: "inherit",
});
process.exitCode = result.status ?? 1;

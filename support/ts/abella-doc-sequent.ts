// Copyright (C) 2023-2026 Inria (Institut National de Recherche
//                          en Informatique et en Automatique)
// See LICENSE for licensing details.

const htmlEscapes: Record<string, string> = {
  "&": "&amp;",
  "<": "&lt;",
  ">": "&gt;",
  '"': "&quot;",
  "'": "&#39;",
};

export function escapeHtml(txt: string): string {
  return txt.replace(/[&<>"']/g, (ch) => htmlEscapes[ch]);
}

type RexHandler = {
  rex: RegExp;
  cls: string;
};

const rexHandlers: Array<RexHandler> = [
  {
    // op_re
    rex: /(:[:=-]?|=(?:&gt;)?|\|-|-&gt;|\\\/?|\/\\|\{|\})/g,
    cls: "s-op",
  },
  {
    // type_re
    rex: /\b(olist|prop|o)\b/g,
    cls: "s-ty",
  },
  {
    // term_re
    rex: /\b(forall|exists|nabla|pi|sigma)\b/g,
    cls: "s-tm",
  },
];

export function fontify(txt: string): string {
  txt = escapeHtml(txt);
  rexHandlers.forEach((hnd) => {
    txt = txt.replaceAll(hnd.rex, `<span class="${hnd.cls}">$1</span>`);
  });
  return txt;
}

export type SequentObj = {
  vars: [string, string | null][];
  hyps: [string, string][];
  goal: string;
  more: number;
  name?: string;
  unfocused?: string;
};

type SequentLine =
  | { kind: "name"; text: string; html: string }
  | { kind: "row"; text: string; html: string; names?: string[] }
  | { kind: "goal"; text: string; html: string }
  | { kind: "more"; text: string; html: string };

function bg(count: number): string {
  return (count & 1) === 0 ? "rl-even" : "rl-odd";
}

function sequentLines(obj: SequentObj, doInsts?: boolean): SequentLine[] {
  const lines: SequentLine[] = [];
  if (obj.name) {
    lines.push({
      kind: "name",
      text: `Subgoal ${obj.name}`,
      html: `<div><span class="rl-name">Subgoal ${obj.name}</span></div>`,
    });
  }
  if (obj.vars && obj.vars.length > 0) {
    const vars: string[] = [];
    const insts: [string, string][] = [];
    obj.vars.forEach((v) => {
      if (v[1]) insts.push([v[0], v[1]]);
      else vars.push(v[0]);
    });
    if (vars.length) {
      const joined = vars.join(" ");
      lines.push({
        kind: "row",
        text: `Variables: ${joined}`,
        html: `<code>Variables: ${joined}</code>`,
        names: vars,
      });
    }
    if (doInsts) {
      insts.forEach((v) => {
        lines.push({
          kind: "row",
          text: `  ${v[0]} <- ${v[1]}`,
          html: `<code>  ${v[0]} &larr; ${v[1]}</code>`,
        });
      });
    }
  }
  obj.hyps.forEach((h) => {
    lines.push({
      kind: "row",
      text: `${h[0]}: ${h[1]}`,
      html:
        `<code><span class="rl-hyp">${h[0]}</span>: ` +
        `${fontify(h[1])}</code>`,
      names: [h[0]],
    });
  });
  lines.push({
    kind: "goal",
    text: obj.goal,
    html: `<div>&nbsp;<code>${fontify(obj.goal)}</code></div>`,
  });
  if (obj.more > 0) {
    const suffix = obj.more > 1 ? "s" : "";
    const msg = `(+ ${obj.more} more subgoal${suffix})`;
    lines.push({
      kind: "more",
      text: msg,
      html: `<div class="rl-more">${msg}</div>`,
    });
  }
  return lines;
}

function renderSequentLines(lines: SequentLine[]): string {
  if (lines.length === 0) return "";
  let repr = '<div class="rl">';
  let count = 0;
  for (const line of lines) {
    if (line.kind === "row") {
      repr += `<div class="${bg(count++)}">${line.html}</div>`;
    } else if (line.kind === "goal") {
      repr += '<div class="rl-line"></div>';
      repr += line.html;
    } else {
      repr += line.html;
    }
  }
  repr += "</div>";
  return repr;
}

export function sequentToString(obj: SequentObj, doInsts?: boolean): string {
  if (obj.unfocused) {
    return `<div class="rl"><div class="rl-more">${obj.unfocused}</div></div>`;
  }
  return renderSequentLines(sequentLines(obj, doInsts));
}

function lineKey(line: SequentLine): string {
  return `${line.kind}\0${line.text}`;
}

export function isBulletCommand(cmd: string): boolean {
  return /^(?:-+|\++|\*+)$/.test(cmd.trim());
}

function commandTokens(command?: string): Set<string> {
  if (!command) return new Set();
  const matches = command.match(/[A-Za-z_'`?$][A-Za-z0-9_'`?$]*/g);
  return new Set(matches ?? []);
}

export function diffSequentsToString(
  before: SequentObj,
  after: SequentObj,
  command?: string,
  doInsts?: boolean
): [string, string] {
  if (before.unfocused || after.unfocused) {
    return [sequentToString(before, doInsts), sequentToString(after, doInsts)];
  }
  const beforeLines = sequentLines(before, doInsts);
  const afterLines = sequentLines(after, doInsts);
  const beforeKeys = new Set(beforeLines.map(lineKey));
  const afterKeys = new Set(afterLines.map(lineKey));
  const hasDiff =
    beforeLines.some((line) => !afterKeys.has(lineKey(line))) ||
    afterLines.some((line) => !beforeKeys.has(lineKey(line)));
  if (!hasDiff) return ["", ""];
  const mentioned = commandTokens(command);
  const onlyBefore = beforeLines.filter(
    (line) =>
      line.kind === "goal" ||
      !afterKeys.has(lineKey(line)) ||
      (line.kind === "row" &&
        (line.names?.some((n) => mentioned.has(n)) ?? false))
  );
  const onlyAfter = afterLines.filter(
    (line) => line.kind === "goal" || !beforeKeys.has(lineKey(line))
  );
  return [renderSequentLines(onlyBefore), renderSequentLines(onlyAfter)];
}

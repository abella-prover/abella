// Copyright (C) 2026 Inria (Institut National de Recherche
//                     en Informatique et en Automatique)
// See LICENSE for licensing details.

import { test } from "node:test";
import assert from "node:assert/strict";
import {
  diffSequentsToString,
  ellipsizeMiddle,
  hoverCommandText,
  isBulletCommand,
  normalizeWhitespace,
  sequentToString,
  stripHintPrefix,
  type SequentObj,
} from "./abella-doc-sequent";

function makeSeq(overrides: Partial<SequentObj> = {}): SequentObj {
  return {
    vars: [],
    hyps: [],
    goal: "true",
    more: 0,
    ...overrides,
  };
}

test("sequentToString renders vars, hyps, turnstile, goal, name, and more", () => {
  const sq = makeSeq({
    name: "1.2",
    vars: [["X", null], ["Y", "Z"]],
    hyps: [["H1", "nat X"], ["H2", "eq X Y"]],
    goal: "nat Y",
    more: 2,
  });
  const html = sequentToString(sq);
  assert.match(html, /<span class="rl-name">Subgoal 1\.2<\/span>/);
  assert.match(html, /<div class="rl-even"><code>Variables: X<\/code><\/div>/);
  assert.match(
    html,
    /<div class="rl-odd"><code><span class="rl-hyp">H1<\/span>: nat X<\/code><\/div>/
  );
  assert.match(
    html,
    /<div class="rl-even"><code><span class="rl-hyp">H2<\/span>: eq X Y<\/code><\/div>/
  );
  assert.match(html, /<div class="rl-line"><\/div><div>&nbsp;<code>nat Y<\/code><\/div>/);
  assert.match(html, /<div class="rl-more">\(\+ 2 more subgoals\)<\/div>/);
});

test("sequentToString renders unfocused state verbatim", () => {
  const sq = makeSeq({ unfocused: "Subgoal 2 is: ..." });
  assert.equal(
    sequentToString(sq),
    '<div class="rl"><div class="rl-more">Subgoal 2 is: ...</div></div>'
  );
});

test("diffSequentsToString shows only added hypotheses plus goals", () => {
  const before = makeSeq({
    hyps: [["H1", "nat X"]],
    goal: "nat X",
  });
  const after = makeSeq({
    hyps: [["H1", "nat X"], ["H2", "even X"]],
    goal: "nat X",
  });
  const [upper, lower] = diffSequentsToString(before, after);
  assert.equal(
    upper,
    '<div class="rl"><div class="rl-line"></div><div>&nbsp;<code>nat X</code></div></div>'
  );
  assert.equal(
    lower,
    '<div class="rl"><div class="rl-even"><code>' +
      '<span class="rl-hyp">H2</span>: even X</code></div>' +
      '<div class="rl-line"></div><div>&nbsp;<code>nat X</code></div></div>'
  );
});

test("diffSequentsToString shows only removed hypotheses plus goals", () => {
  const before = makeSeq({
    hyps: [["H1", "nat X"], ["H2", "even X"]],
    goal: "nat X",
  });
  const after = makeSeq({
    hyps: [["H1", "nat X"]],
    goal: "nat X",
  });
  const [upper, lower] = diffSequentsToString(before, after);
  assert.equal(
    upper,
    '<div class="rl"><div class="rl-even"><code>' +
      '<span class="rl-hyp">H2</span>: even X</code></div>' +
      '<div class="rl-line"></div><div>&nbsp;<code>nat X</code></div></div>'
  );
  assert.equal(
    lower,
    '<div class="rl"><div class="rl-line"></div><div>&nbsp;<code>nat X</code></div></div>'
  );
});

test("diffSequentsToString omits shared hyps and re-indexes row parity", () => {
  const before = makeSeq({
    vars: [["X", null]],
    hyps: [["H1", "nat X"], ["H2", "old X"], ["H3", "keep X"]],
    goal: "old_goal X",
  });
  const after = makeSeq({
    vars: [["X", null], ["Y", null]],
    hyps: [["H1", "nat X"], ["H3", "keep X"], ["H4", "new Y"]],
    goal: "new_goal X Y",
  });
  const [upper, lower] = diffSequentsToString(before, after);
  assert.ok(!upper.includes("H1"));
  assert.ok(!upper.includes("H3"));
  assert.ok(upper.includes('<div class="rl-even"><code>Variables: X</code></div>'));
  assert.ok(
    upper.includes(
      '<div class="rl-odd"><code><span class="rl-hyp">H2</span>: old X</code></div>'
    )
  );
  assert.ok(upper.includes('<div class="rl-line"></div><div>&nbsp;<code>old_goal X</code></div>'));

  assert.ok(!lower.includes("H1"));
  assert.ok(!lower.includes("H3"));
  assert.ok(lower.includes('<div class="rl-even"><code>Variables: X Y</code></div>'));
  assert.ok(
    lower.includes(
      '<div class="rl-odd"><code><span class="rl-hyp">H4</span>: new Y</code></div>'
    )
  );
  assert.ok(
    lower.includes('<div class="rl-line"></div><div>&nbsp;<code>new_goal X Y</code></div>')
  );
});

test("diffSequentsToString handles name and more changes vs identical", () => {
  const before = makeSeq({ name: "1", goal: "g", more: 1 });
  const afterSame = makeSeq({ name: "1", goal: "g", more: 1 });
  assert.deepEqual(diffSequentsToString(before, afterSame), ["", ""]);

  const afterDiff = makeSeq({ name: "2", goal: "g", more: 0 });
  const [upper, lower] = diffSequentsToString(before, afterDiff);
  assert.equal(
    upper,
    '<div class="rl"><div><span class="rl-name">Subgoal 1</span></div>' +
      '<div class="rl-line"></div><div>&nbsp;<code>g</code></div>' +
      '<div class="rl-more">(+ 1 more subgoal)</div></div>'
  );
  assert.equal(
    lower,
    '<div class="rl"><div><span class="rl-name">Subgoal 2</span></div>' +
      '<div class="rl-line"></div><div>&nbsp;<code>g</code></div></div>'
  );
});

test("diffSequentsToString falls back to full sequents when unfocused", () => {
  const before = makeSeq({ hyps: [["H1", "nat X"]], goal: "nat X" });
  const after = makeSeq({ unfocused: "Subgoal 2 is: ..." });
  const [upper, lower] = diffSequentsToString(before, after);
  assert.equal(upper, sequentToString(before));
  assert.equal(lower, sequentToString(after));
});

test("isBulletCommand recognizes bullet commands only", () => {
  for (const cmd of ["-", "--", "+", "++", "*", "**", "  -  ", "\n+\t"]) {
    assert.equal(isBulletCommand(cmd), true, `expected bullet: ${cmd}`);
  }
  for (const cmd of ["", "search.", "-+", "intros.", "1: search."]) {
    assert.equal(isBulletCommand(cmd), false, `expected non-bullet: ${cmd}`);
  }
});

test("normalizeWhitespace collapses runs of whitespace and trims", () => {
  assert.equal(
    normalizeWhitespace("  apply IH to *H\n    with G = of n1 S.  "),
    "apply IH to *H with G = of n1 S."
  );
  assert.equal(normalizeWhitespace("\n\tsearch.\n"), "search.");
});

test("ellipsizeMiddle leaves text within the limit unchanged", () => {
  assert.equal(ellipsizeMiddle("search.", 35), "search.");
  assert.equal(ellipsizeMiddle("a".repeat(35), 35), "a".repeat(35));
});

test("ellipsizeMiddle caps long text with a middle ellipsis", () => {
  const result = ellipsizeMiddle(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ", 35);
  assert.equal(result.length, 35);
  assert.equal(result, "abcdefghijklmnop...KLMNOPQRSTUVWXYZ");
  assert.equal(ellipsizeMiddle("abcdefgh", 4), "a...");
});

test("ellipsizeMiddle does not split words at the cut points", () => {
  assert.equal(ellipsizeMiddle("foo x1 bar y2", 11), "foo ... y2");
  assert.equal(ellipsizeMiddle("foo bar baz qux", 12), "foo ... qux");
  assert.equal(
    ellipsizeMiddle("apply ofsub_mem_sub to HofsubSS HmemSS", 35),
    "apply ofsub_mem_sub to ... HmemSS"
  );
});

test("stripHintPrefix removes hint alternatives and their colon", () => {
  assert.equal(stripHintPrefix("H1 H2 : apply foo"), "apply foo");
  assert.equal(stripHintPrefix("[H1 | !X H2] : search."), "search.");
  assert.equal(stripHintPrefix("_ !X : case H"), "case H");
  assert.equal(stripHintPrefix("apply foo with bar"), "apply foo with bar");
});

test("hoverCommandText drops hints before ellipsizing the tactic", () => {
  assert.equal(
    hoverCommandText("Hverylong Hanotherverylong : apply foo with bar", 35),
    "apply foo with bar"
  );
  assert.equal(hoverCommandText("H1 : search.", 35), "H1 : search.");
  assert.equal(
    hoverCommandText(
      "HmemD Hname HofM : apply ofsub_mem_sub to HofsubSS HmemSS", 35),
    "apply ofsub_mem_sub to ... HmemSS"
  );
  assert.equal(
    hoverCommandText(
      "H1 : apply foo with bar baz quux corge grault garply waldo fred " +
        "plugh", 35),
    "apply foo with ... waldo fred plugh"
  );
});

test("diffSequentsToString includes unchanged hyps mentioned in command above only", () => {
  const before = makeSeq({
    hyps: [
      ["IH", "forall X, p X -> q X"],
      ["H1", "r X"],
      ["H2", "p X"],
      ["H20", "s X"],
      ["H3", "t X"],
    ],
    goal: "u X",
  });
  const after = makeSeq({
    hyps: [
      ["IH", "forall X, p X -> q X"],
      ["H1", "r X"],
      ["H2", "p X"],
      ["H20", "s X"],
      ["H3", "t X"],
      ["H4", "q X"],
    ],
    goal: "u X",
  });
  const [upper, lower] = diffSequentsToString(
    before,
    after,
    "apply IH to H2 H3."
  );
  assert.ok(upper.includes(">IH<"));
  assert.ok(upper.includes(">H2<"));
  assert.ok(upper.includes(">H3<"));
  assert.ok(!upper.includes(">H1<"));
  assert.ok(!upper.includes(">H20<"));
  assert.ok(!lower.includes(">IH<"));
  assert.ok(!lower.includes(">H2<"));
  assert.ok(!lower.includes(">H3<"));
  assert.ok(lower.includes(">H4<"));
});

test("diffSequentsToString includes unchanged variables mentioned in command above only", () => {
  const before = makeSeq({
    vars: [["X", null], ["Y", null]],
    hyps: [["H1", "p X"]],
    goal: "exists Z, p Z",
  });
  const after = makeSeq({
    vars: [["X", null], ["Y", null]],
    hyps: [["H1", "p X"]],
    goal: "p X",
  });
  const [upper, lower] = diffSequentsToString(before, after, "exists X.");
  assert.ok(upper.includes("Variables: X Y"));
  assert.ok(!lower.includes("Variables:"));
});

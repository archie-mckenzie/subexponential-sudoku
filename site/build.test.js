import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { walkthrough } from "./examples.js";

const html = readFileSync("dist/index.html", "utf8");
const readme = readFileSync("README.md", "utf8").replaceAll("\r\n", "\n");

test("the page uses the README title, subtitle, verification steps and references", () => {
  const [title, subtitle] = readme.split("\n\n");
  assert.ok(html.includes(`<h1>${title.slice(2)}</h1>`));
  assert.ok(html.includes(`<p>${subtitle}</p>`));
  assert.ok(html.includes("./scripts/verify-sudoku"));
  const refs = readme.split("## References\n")[1].split("\n## ")[0];
  const links = Array.from(refs.matchAll(/\]\((https?:[^)]+)\)/g), m => m[1]);
  const bottom = html.split('<section id="references"')[1].split("</section>")[0];
  assert.deepEqual(Array.from(bottom.matchAll(/href="([^"]+)"/g), m => m[1]), links);
});

test("the walkthrough renders in full with local assets and GitHub proof links", () => {
  for (const [, heading] of walkthrough.matchAll(/^## (.+)$/gm)) {
    assert.ok(html.includes(`<h2>${heading}</h2>`), heading);
  }
  assert.doesNotMatch(html, /<!-- figure:|{{\w+}}|katex-error|src="https?:/);
  assert.equal(html.match(/<figure /g).length, 6);
  for (const [, path] of walkthrough.matchAll(/\]\(\.\.\/(verification\/[^)]+)\)/g)) {
    assert.ok(html.includes(`/${path}"`), path);
  }
  assert.match(html, /github\.com\/archie-mckenzie\/subexponential-sudoku\/blob\/([a-f0-9]{40}|main)\/verification\//);
});

test("swapped tags have equal signed sums and distinct square sums", () => {
  const totals = [...html.matchAll(/Error sum <strong>(\d+)<\/strong>.*Sum of squares <strong>(\d+)<\/strong>/g)];
  assert.deepEqual(totals.map(m => m.slice(1)), [["0", "0"], ["0", "2"], ["0", "8"]]);
});

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import test from "node:test";
import MarkdownIt from "markdown-it";

const html = readFileSync("dist/index.html", "utf8");
const article = html.match(/<main id="top">\n([\s\S]*?)<\/main>/)[1];
const base = article.match(/href="(https:\/\/github\.com\/archie-mckenzie\/subexponential-sudoku\/blob\/([a-f0-9]{40})\/)verification\//);
const git = (...args) => execFileSync("git", args, { encoding: "utf8" });

test("the entire page body is the original README with absolute proof links", () => {
  const original = git("show", `${base[2]}:README.md`);
  assert.equal(article.replaceAll(base[1], ""), new MarkdownIt().render(original));
  assert.doesNotMatch(html, /<script|<figure|<button/);
});

test("every proof link resolves at the README revision", () => {
  const files = new Set(git("ls-tree", "-r", "--name-only", base[2]).split("\n"));
  const links = [...article.matchAll(/href="([^"]+)"/g)].map(match => match[1]);
  assert.equal(links.filter(url => url.startsWith(base[1])).length, 19);
  for (const url of links) {
    assert.match(url, /^https:\/\//);
    if (url.startsWith(base[1])) assert.ok(files.has(url.slice(base[1].length)), url);
  }
});

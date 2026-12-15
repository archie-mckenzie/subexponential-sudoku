import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import test from "node:test";
import { base, md } from "./source.js";
import { clues, solution } from "./board.js";

const html = readFileSync("dist/index.html", "utf8");
const article = html.match(/<article>([\s\S]*?)<\/article>/)[1];

test("the article renders the entire working README in order", () => {
  const expected = md.render(readFileSync("README.md", "utf8"));
  const content = article
    .replace(/<svg[\s\S]*?<\/svg>|<button[\s\S]*?<\/button>/g, "")
    .replace(/<\/?(?:figure|figcaption)\b[^>]*>/g, "");
  const normalize = s => s.replace(/>\s+</g, "><").trim();
  assert.equal(normalize(content), normalize(expected));
  assert.match(content, /<math [^>]*display="block"/);
  assert.doesNotMatch(content, /\$\$|katex-error/);
});

test("the references come last and all in-page links resolve", () => {
  const references = article.slice(article.lastIndexOf("<h2 "));
  assert.match(references, /^<h2 id="references">References<\/h2>\s*<ul>[\s\S]*<\/ul>\s*$/);
  assert.equal((references.match(/<li>\s*.*?<a href="https:\/\//g) || []).length, 4);
  for (const [, id] of html.matchAll(/href="#([^"]+)"/g)) {
    assert.ok(html.includes(`id="${id}"`), id);
  }
});

test("the article links to proof files and the README at the same revision", () => {
  const links = [...article.matchAll(/href="([^"]+)"/g)].map(match => match[1]);
  assert.ok(links.includes(base + "verification/Sudoku/Offset/OffsetSolver.lean"));
  assert.ok(links.includes(base + "verification/Sudoku/Offset/UniformSolver.lean"));
  assert.ok(links.includes(base + "docs/offset-algorithm.md"));
  for (const url of links) {
    assert.match(url, /^(https:\/\/|#)/);
    if (url.startsWith(base)) assert.ok(existsSync(url.slice(base.length).split("#")[0]), url);
  }
  assert.ok(html.includes(`href="${base}README.md"`));
});

test("the sample completion respects every clue, row, column and box", () => {
  assert.equal(clues.length, 81);
  assert.equal(solution.length, 81);
  assert.equal(clues.replaceAll(".", "").length, 36);
  const houses = Array.from({ length: 27 }, () => []);
  for (let i = 0; i < 81; i++) {
    const r = Math.floor(i / 9);
    const c = i % 9;
    if (clues[i] !== ".") assert.equal(solution[i], clues[i]);
    houses[r].push(solution[i]);
    houses[9 + c].push(solution[i]);
    houses[18 + 3 * Math.floor(r / 3) + Math.floor(c / 3)].push(solution[i]);
  }
  for (const digits of houses) assert.equal(digits.sort().join(""), "123456789");
});

test("Open Graph and X share the article title, description and rendered PNG", () => {
  const meta = Object.fromEntries([...html.matchAll(
    /<meta (?:property|name)="([^"]+)" content="([^"]+)">/g
  )].map(([, key, value]) => [key, value]));
  const title = article.match(/<h1[^>]*>([^<]+)<\/h1>/)[1];
  const description = article.match(/<p>([^<]+)<\/p>/)[1].replaceAll("\n", " ");
  const author = article.match(/<figcaption>[\s\S]*?<a [^>]*>([^<]+)<\/a>/)[1];

  assert.equal(meta["twitter:card"], "summary_large_image");
  assert.equal(meta["og:image:type"], "image/png");
  assert.ok(meta["og:image:alt"].includes(title));
  assert.ok(meta["og:image:alt"].includes(author));
  for (const prefix of ["og", "twitter"]) {
    assert.equal(meta[prefix + ":title"], title);
    assert.equal(meta[prefix + ":description"], description);
    assert.equal(meta[prefix + ":image"], "https://sudoku.archiemckenzie.com/og.png");
    assert.equal(meta[prefix + ":image:alt"], meta["og:image:alt"]);
  }

  const png = readFileSync("dist/og.png");
  assert.equal(png.subarray(0, 8).toString("hex"), "89504e470d0a1a0a");
  assert.equal(png.readUInt32BE(16), 1200);
  assert.equal(png.readUInt32BE(20), 630);
  assert.equal(meta["og:image:width"], String(png.readUInt32BE(16)));
  assert.equal(meta["og:image:height"], String(png.readUInt32BE(20)));
});

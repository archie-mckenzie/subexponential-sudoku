import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { base, md, repo } from "./source.js";
import { board } from "./board.js";

const readme = readFileSync("README.md", "utf8").replaceAll("\r\n", "\n");
const [heading, lead, statement, byline, ...sections] = readme.trim().split(/\n{2,}/);
const author = byline?.match(/^\[(.+?)\]\((https:\/\/[^)]+)\)/);
if (!heading.startsWith("# ") || !author || !sections[0]?.startsWith("## ")) {
  throw Error("Expected a README title, subtitle, opening statement, linked byline and sections");
}

const slots = {
  title: md.utils.escapeHtml(heading.slice(2)),
  subtitle: md.utils.escapeHtml(lead.replaceAll("\n", " ")),
  domain: "https://sudoku.archiemckenzie.com/",
  repo,
  source: base + "README.md",
  author: `<a href="${md.utils.escapeHtml(author[2])}">← ${md.utils.escapeHtml(author[1])}</a>`,
  intro: md.render(heading + "\n\n" + lead),
  board: board(),
  credit: md.render(statement + "\n\n" + byline),
  body: md.render(sections.join("\n\n")),
};

const html = readFileSync("site/index.html", "utf8").replace(/{{(\w+)}}/g, (_, name) => {
  if (!slots[name]) throw Error(`Missing template value: ${name}`);
  return slots[name];
});
mkdirSync("dist", { recursive: true });
writeFileSync("dist/index.html", html);
for (const asset of ["style.css", "icon.svg", "controls.js"]) {
  copyFileSync(`site/${asset}`, `dist/${asset}`);
}

import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { base, md, repo } from "./source.js";
import { board } from "./board.js";
import { renderCard } from "./card.js";

const readme = readFileSync("README.md", "utf8").replaceAll("\r\n", "\n");
const [heading, lead, statement, byline, ...sections] = readme.trim().split(/\n{2,}/);
const authorName = byline?.match(/^\[([^\]]+)\]\(/)?.[1];
if (!heading.startsWith("# ") || !lead || !statement || !authorName || !sections[0]?.startsWith("## ")) {
  throw Error("Expected a README title, subtitle, opening statement, linked byline and sections");
}

const title = md.utils.escapeHtml(heading.slice(2));
const author = md.utils.escapeHtml(authorName);
const domain = "https://sudoku.archiemckenzie.com/";
const card = renderCard(title, author);
const slots = {
  title,
  author,
  domain,
  image: new URL("og.png", domain).href,
  imageWidth: card.width,
  imageHeight: card.height,
  imageAlt: `${title} by ${author}, beside a Sudoku grid with blue, gold, and green bands.`,
  subtitle: md.utils.escapeHtml(lead.replaceAll("\n", " ")),
  repo,
  source: base + "README.md",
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
writeFileSync("dist/og.png", card.asPng());
for (const asset of ["style.css", "icon.svg", "controls.js"]) {
  copyFileSync(`site/${asset}`, `dist/${asset}`);
}

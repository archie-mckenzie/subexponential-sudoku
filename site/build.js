import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { tex } from "@mdit/plugin-tex";
import katex from "katex";
import MarkdownIt from "markdown-it";
import { story, walkthrough } from "./examples.js";
import { figures, opening } from "./figures.js";

const repo = "https://github.com/archie-mckenzie/subexponential-sudoku";
const revision = existsSync(".git")
  ? execFileSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).trim()
  : "main";
const blob = `${repo}/blob/${revision}/`;
const read = path => readFileSync(path, "utf8").replaceAll("\r\n", "\n");
const readme = read("README.md");

const md = new MarkdownIt({ html: true }).use(tex, {
  render: (formula, displayMode) => katex.renderToString(formula, {
    displayMode, output: "mathml", throwOnError: true,
  }),
});

// Markdown links point to the same proof files on GitHub and on the site.
md.renderer.rules.link_open = (tokens, i, options, { file }, self) => {
  const token = tokens[i];
  const href = token.attrGet("href");
  if (!/^(https?:|#)/.test(href)) {
    const target = join(dirname(file), href);
    if (!existsSync(target.split("#")[0])) throw Error(`Missing link in ${file}: ${href}`);
    token.attrSet("href", blob + target);
  }
  return self.renderToken(tokens, i, options);
};

function section(name) {
  const part = readme.split(/^## /m).find(s => s.startsWith(name + "\n"));
  if (!part) throw Error(`Missing README section: ${name}`);
  return md.render(part.slice(name.length), { file: "README.md" });
}

const [heading, subtitle] = readme.split("\n\n");
const domain = readme.match(/\[Interactive walkthrough\]\((https:\/\/[^)]+)\)/)?.[1];
const credit = readme.split("<!-- credit -->")[1]?.trim().split("\n\n")[0];
if (!domain || !credit) throw Error("Expected a walkthrough URL and proof credit in README.md");
const title = md.utils.escapeHtml(heading.replace(/^# /, ""));
const author = credit.match(/^\[(.+?)\]\((https:\/\/[^)]+)\)/);
if (!author) throw Error("Start the README credit with a link to the author");
const [, steps, ...chapters] = walkthrough.trim().split(/\n\n(?=1\. |## )/);
const slides = md.render(steps, { file: story });
const article = md.render(chapters.join("\n\n"), { file: story })
  .replace(/<!-- figure: (\w+) -->(?:\s*(<table>[\s\S]*?<\/table>))?/g, (_, name, table) => {
    if (!Object.hasOwn(figures, name)) throw Error(`Unknown figure: ${name}`);
    return figures[name]() + (table ? `<noscript>${table}</noscript>` : "");
  });

const slots = {
  title, subtitle: md.utils.escapeHtml(subtitle), domain, repo,
  author: `<a href="${md.utils.escapeHtml(author[2])}">← ${md.utils.escapeHtml(author[1])}</a>`,
  opening: opening(slides),
  article,
  theorem: section("Main theorem"),
  checks: section("Check the proof"),
  credit: md.render(credit, { file: "README.md" }),
  references: section("References"),
  source: blob + story,
};

const html = read("site/index.html").replace(/{{(\w+)}}/g, (_, key) => {
  if (!slots[key]) throw Error(`Missing template value: ${key}`);
  return slots[key];
});
mkdirSync("dist", { recursive: true });
writeFileSync("dist/index.html", html);
for (const file of ["style.css", "icon.svg", "interact.js"]) {
  copyFileSync(`site/${file}`, `dist/${file}`);
}

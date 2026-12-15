import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { tex } from "@mdit/plugin-tex";
import katex from "katex";
import MarkdownIt from "markdown-it";

export const repo = "https://github.com/archie-mckenzie/subexponential-sudoku";
const revision = existsSync(".git")
  ? execFileSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).trim()
  : "main";
export const base = `${repo}/blob/${revision}/`;

export const md = new MarkdownIt().use(tex, {
  render: (formula, displayMode) => katex.renderToString(formula, {
    displayMode, output: "mathml", throwOnError: true,
  }),
});

// Keep the README's in-page links local and send file links to this checkout on GitHub.
md.renderer.rules.link_open = (tokens, i, options, env, self) => {
  const token = tokens[i];
  const href = token.attrGet("href");
  if (!/^(?:[a-z]+:|#)/i.test(href)) {
    if (!existsSync(href.split("#")[0])) throw Error(`Broken README link: ${href}`);
    token.attrSet("href", base + href);
  }
  return self.renderToken(tokens, i, options);
};

md.renderer.rules.heading_open = (tokens, i, options, env, self) => {
  const slug = tokens[i + 1].content.toLowerCase().replace(/[^\w -]/g, "").replaceAll(" ", "-");
  tokens[i].attrSet("id", slug);
  return self.renderToken(tokens, i, options);
};

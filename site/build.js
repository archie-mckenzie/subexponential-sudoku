import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import MarkdownIt from "markdown-it";

// The original README and its proof links must stay together when the PRs merge.
const repo = "archie-mckenzie/subexponential-sudoku";
const revision = "d052e9c173000a9ea23f9601f4d0a7bd85053345";
const base = `https://github.com/${repo}/blob/${revision}/`;

async function originalReadme() {
  const local = spawnSync("git", ["show", `${revision}:README.md`], { encoding: "utf8" });
  if (local.status === 0) return local.stdout;

  // Shallow deploy checkouts may lack the original commit.
  const response = await fetch(`https://raw.githubusercontent.com/${repo}/${revision}/README.md`);
  if (!response.ok) throw Error(`Cannot load original README: HTTP ${response.status}`);
  return response.text();
}

const readme = await originalReadme();
const digest = createHash("sha256").update(readme).digest("hex");
if (digest !== "878627011afaf90853819c4a93f2b1849b764bd6d12bbb58eb024be03a64b36d") {
  throw Error("The README does not match the original revision");
}

const md = new MarkdownIt();
const title = md.utils.escapeHtml(readme.match(/^# (.+)$/m)[1]);
const description = md.utils.escapeHtml(readme.split("\n\n")[1].replaceAll("\n", " "));
const article = md.render(readme).replaceAll('href="verification/', `href="${base}verification/`);
const css = name => readFileSync(`node_modules/github-markdown-css/${name}`, "utf8");

mkdirSync("dist", { recursive: true });
writeFileSync("dist/style.css", `/*! ${css("license")} */\n${css("github-markdown.css")}
body { margin: 0; }
main { max-width: 860px; margin: 0 auto; padding: 40px 28px; }
.markdown-body main > h1:first-child { margin-top: 0; }
@media (max-width: 767px) { main { padding: 24px 16px; } }
`);
writeFileSync("dist/index.html", `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${title}</title>
  <meta name="description" content="${description}">
  <link rel="canonical" href="https://sudoku.archiemckenzie.com/">
  <link rel="stylesheet" href="style.css">
</head>
<body class="markdown-body">
<main id="top">
${article}</main>
</body>
</html>
`);

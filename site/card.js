import { fileURLToPath } from "node:url";
import { Resvg } from "@resvg/resvg-js";
import { boardBands } from "./board.js";

// Use the article's bundled KaTeX fonts, even on hosts without system fonts.
const fontFiles = ["Main-Bold", "SansSerif-Regular"].map(name =>
  fileURLToPath(import.meta.resolve(`katex/dist/fonts/KaTeX_${name}.ttf`))
);

export function renderCard(title, author) {
  const [first, ...rest] = title.split(/\s+/);
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630">
    <style>
      .blue .wash { fill: #d3e7ff }
      .gold .wash { fill: #ffe5bd }
      .green .wash { fill: #ccefe2 }
      .fine, .heavy { fill: none; stroke: #1c1917 }
      .fine { stroke-width: .85; opacity: .4 }
      .heavy { stroke-width: 1.8 }
      .grid text { font-family: KaTeX_SansSerif; font-size: 22px; text-anchor: middle }
      .answer { display: none }
    </style>
    <rect width="100%" height="100%" fill="#fffefa"/>
    <g fill="#1c1917">
      <g font-family="KaTeX_Main" font-weight="bold">
        <text x="65" y="242" font-size="76" letter-spacing="-2">${first}</text>
        <text x="61" y="360" font-size="125" letter-spacing="-5">${rest.join(" ")}</text>
      </g>
      <text x="70" y="444" font-family="KaTeX_SansSerif" font-size="37" fill="#625d5a">${author}</text>
      <g class="grid" transform="translate(698 86) scale(1.33)">${boardBands()}</g>
    </g>
  </svg>`;

  return new Resvg(svg, { font: { loadSystemFonts: false, fontFiles } }).render();
}

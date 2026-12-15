export const solution = [
  "534678912",
  "672195348",
  "198342567",
  "859761423",
  "426853791",
  "713924856",
  "961537284",
  "287419635",
  "345286179",
].join("");

export const clues = [
  "53...8..2",
  "..2.953..",
  "1..3..56.",
  ".5.76.4..",
  "42.....91",
  "..3.24.5.",
  ".61..7..4",
  "..741.6..",
  "3..2...79",
].join("");

// The interactive board and the static share image use the same SVG bands.
export function boardBands() {
  return ["blue", "gold", "green"].map((color, b) => {
    const start = b * 27;
    const digits = [...solution.slice(start, start + 27)].map((digit, i) => {
      const fill = clues[start + i] === "." ? ' class="answer"' : "";
      return `<text x="${18 + i % 9 * 36}" y="${18 + Math.floor(i / 9) * 36}" dy=".35em"${fill}>${digit}</text>`;
    });
    return `<g class="${color}" transform="translate(0 ${b * 118})">
      <rect class="wash" width="324" height="108"/>
      <path class="fine" d="M36 0v108M72 0v108M144 0v108M180 0v108M252 0v108M288 0v108M0 36h324M0 72h324"/>
      <path class="heavy" d="M0 0H324V108H0ZM108 0v108M216 0v108"/>
      ${digits.join("")}
    </g>`;
  }).join("");
}

export function board() {
  return `<svg id="board" class="grid" role="img" aria-label="Sudoku puzzle with 36 clues" viewBox="-1 -1 326 346">${boardBands()}</svg>`;
}

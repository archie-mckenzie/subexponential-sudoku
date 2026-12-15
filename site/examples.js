import { readFileSync } from "node:fs";

export const story = "docs/walkthrough.md";
export const walkthrough = readFileSync(story, "utf8").replaceAll("\r\n", "\n");

// GitHub displays the tables as written. The site turns each row into a grid.
function boards(name, height) {
  const lines = walkthrough.split(`<!-- figure: ${name} -->`)[1].trim().split("\n\n")[0].split("\n");
  return lines.slice(2).map(line => {
    const [, ...rows] = line.split("|").slice(1, -1).map(cell => cell.trim());
    if (rows.length !== height || rows.some(row => !/^[1-4]{4}$/.test(row))) {
      throw Error(`Malformed Sudoku row in ${name}: ${line}`);
    }
    return rows.join("");
  });
}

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

// Swapping two digits in one row and box leaves only the column rule at risk.
export const proposal = solution.slice(0, 3) + solution[4] + solution[3] + solution.slice(5);

const [A, B, C, D] = boards("bands", 2);
export const bands = { A, B, C, D };
export const twoWays = boards("recovery", 4);

export function conflicts(board) {
  const side = Math.sqrt(board.length);
  const repeated = new Set();
  for (let i = 0; i < board.length; i++) {
    if (board[i] === ".") continue;
    for (let j = i + side; j < board.length; j += side) {
      if (board[i] === board[j]) repeated.add(i).add(j);
    }
  }
  return repeated;
}

export const common = (a, b) => [...a].map((d, i) => d === b[i] ? d : ".").join("");

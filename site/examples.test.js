import assert from "node:assert/strict";
import test from "node:test";
import { bands, clues, conflicts, proposal, solution, twoWays, common } from "./examples.js";

function checkRowsAndBoxes(board, givens, box) {
  const side = box ** 2;
  const digits = "123456789".slice(0, side);
  assert.equal(board.length, side ** 2);
  assert.equal(givens.length, board.length);
  const boxes = Array.from({ length: side }, () => []);
  for (let row = 0; row < side; row++) {
    const line = board.slice(row * side, (row + 1) * side);
    assert.equal([...line].sort().join(""), digits);
    for (let col = 0; col < side; col++) {
      const clue = givens[row * side + col];
      if (clue !== ".") assert.equal(line[col], clue);
      boxes[Math.floor(row / box) * box + Math.floor(col / box)].push(line[col]);
    }
  }
  for (const cells of boxes) assert.equal(cells.sort().join(""), digits);
}

test("the swap breaks just two columns and preserves every clue", () => {
  assert.equal(clues.replaceAll(".", "").length, 36);
  assert.equal(clues.slice(3, 5), "..");
  checkRowsAndBoxes(solution, clues, 3);
  checkRowsAndBoxes(proposal, clues, 3);
  assert.equal(conflicts(clues).size, 0);
  assert.equal(conflicts(solution).size, 0);
  assert.deepEqual(conflicts(proposal), new Set([3, 4, 30, 31]));
});

test("all four band pairs fit the clues, rows and boxes, but only BC fits the columns", () => {
  const solutions = [];
  for (const top of ["A", "B"]) {
    for (const bottom of ["C", "D"]) {
      const board = bands[top] + bands[bottom];
      checkRowsAndBoxes(board, "2.3..3.24.2..2.4", 2);
      if (!conflicts(board).size) solutions.push(top + bottom);
    }
  }
  assert.deepEqual(solutions, ["BC"]);
});

test("a repeated digit marks every copy in its column and ignores blanks", () => {
  assert.deepEqual(conflicts("1...1.......11.."), new Set([0, 4, 12]));
});

test("each choice for the second cell keeps one valid solution", () => {
  const givens = common(...twoWays);
  assert.equal(givens, "2.1..1.21.2..2.1");
  assert.deepEqual(twoWays.map(board => board[1]), ["3", "4"]);
  for (const board of twoWays) {
    checkRowsAndBoxes(board, givens, 2);
    assert.equal(conflicts(board).size, 0);
  }
});

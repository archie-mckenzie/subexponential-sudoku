const theme = document.querySelector("#theme");
theme.hidden = false;
theme.onclick = () => {
  const root = document.documentElement;
  root.dataset.theme = getComputedStyle(root).colorScheme === "dark" ? "light" : "dark";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
};

const board = document.querySelector("#board");
const reveal = document.querySelector("#reveal");
reveal.hidden = false;
reveal.onclick = () => {
  const solved = board.classList.toggle("solved");
  board.setAttribute("aria-label", solved ? "Completed Sudoku grid" : "Sudoku puzzle with 36 clues");
  reveal.querySelector("span").textContent = solved ? "Show clues" : "Show solution";
};

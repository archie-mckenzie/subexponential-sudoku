const theme = document.querySelector("#theme");
theme.hidden = false;
theme.onclick = () => {
  const root = document.documentElement;
  root.dataset.theme = getComputedStyle(root).colorScheme === "dark" ? "light" : "dark";
  try { localStorage.setItem("theme", root.dataset.theme); } catch {}
};

function display(figure, key) {
  for (const panel of figure.querySelectorAll("[data-view]")) {
    panel.hidden = panel.dataset.view !== String(key);
  }
}

const opening = document.querySelector(".opening");
const slides = opening.querySelectorAll("li");
const dots = opening.querySelectorAll(".dots button");
const controls = opening.querySelector(".controls");
let step = 0;

function show(index) {
  step = (index + slides.length) % slides.length;
  slides.forEach((li, i) => { li.hidden = step !== i; });
  dots.forEach((dot, i) => dot.setAttribute("aria-current", step === i));
  display(opening, step);
}
controls.firstElementChild.onclick = () => show(step - 1);
controls.lastElementChild.onclick = () => show(step + 1);
dots.forEach((dot, i) => { dot.onclick = () => show(i); });
controls.onkeydown = event => {
  if (event.key === "ArrowLeft") show(step - 1);
  if (event.key === "ArrowRight") show(step + 1);
};
show(0);
controls.hidden = false;

for (const group of document.querySelectorAll(".choices")) {
  const figure = group.closest("figure");
  const buttons = group.querySelectorAll("button");
  buttons.forEach((button, i) => {
    button.onclick = () => {
      for (const other of buttons) other.setAttribute("aria-pressed", other === button);
      if (figure.classList.contains("pairs")) {
        const chosen = figure.querySelectorAll('[aria-pressed="true"]');
        display(figure, chosen[0].textContent + chosen[1].textContent);
      } else if (figure.classList.contains("recovery")) {
        const solutions = figure.querySelectorAll(".solutions > div");
        solutions.forEach((el, j) => el.classList.toggle("removed", j + 1 === i));
        figure.querySelector("output").textContent = i ? "1 solution" : "2 solutions";
      } else {
        display(figure, i);
      }
    };
  });
}

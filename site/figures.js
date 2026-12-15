import { bands, clues, conflicts, proposal, solution, twoWays, common } from "./examples.js";

const draw = (n, render) => Array.from({ length: n }, (_, i) => render(i)).join("");
const colors = ["blue", "gold", "green"];
const arrow = '<svg aria-hidden="true" viewBox="0 0 20 20" width="20" height="20"><path d="M3 10h14m-6-6 6 6-6 6" fill="none" stroke="currentColor" stroke-width="1.45" stroke-linecap="round" stroke-linejoin="round"/></svg>';

// Draw one strip per band. The strips can move without distorting any cells.
function grid(board, given, split, check) {
  const side = Math.sqrt(board.length);
  const box = Math.sqrt(side);
  const errors = check ? conflicts(board) : new Set();
  const width = side * 36;
  const height = box * 36;
  const gap = side === 9 ? 10 : 7;
  const total = width + (box - 1) * gap;
  const label = board.match(new RegExp(`.{${side}}`, "g")).join(", ").replaceAll(".", "·");
  const strips = draw(box, band => {
    const top = band * height + (split ? band : (box - 1) / 2) * gap;
    const cells = draw(side * box, pos => {
      const i = band * side * box + pos;
      const x = (pos % side) * 36 + 18;
      const y = Math.floor(pos / side) * 36 + 18;
      const error = errors.has(i);
      const style = error ? "error" : given[i] === "." ? "pencil" : "ink";
      return `<g class="${style}">${error ? `<circle cx="${x}" cy="${y}" r="14"/>` : ""}
        <text x="${x}" y="${y}" dy=".35em">${board[i] === "." ? "" : board[i]}</text></g>`;
    });
    return `<g class="strip ${colors[band === box - 1 ? 2 : band]}" style="transform:translateY(${top}px)">
      <rect class="wash" width="${width}" height="${height}"/>
      <path class="fine" d="${draw(side - 1, i => `M${36 * (i+1)} 0v${height}`)}${draw(box - 1, i => `M0 ${36 * (i+1)}h${width}`)}"/>
      <path class="heavy" d="M0 0H${width}V${height}H0Z${draw(box - 1, i => `M${height * (i+1)} 0v${height}`)}"/>
      ${cells}</g>`;
  });
  return `<svg class="grid" role="img" aria-label="${side} by ${side} Sudoku. Rows: ${label}" viewBox="-1 -1 ${width+2} ${total+2}">${strips}</svg>`;
}

// Pre-render every state. Changing a figure only toggles visibility in the browser.
function view(key, visible, contents) {
  return `<div data-view="${key}"${visible ? "" : " hidden"}>${contents}</div>`;
}

export function opening(slides) {
  let index = 0;
  const count = slides.match(/<li>/g).length;
  if (count !== 4) throw Error("Expected one caption for each of the four boards");
  slides = slides.replaceAll("<li>", () => `<li><span class="step">Step ${++index} of ${count}</span>`);
  return `<figure class="opening" aria-label="A Sudoku in four steps">
    <div class="board">${[clues, proposal, proposal, solution].map((board, i) =>
      view(i, i === 0, grid(board, clues, i < 2, i === 2))
    ).join("")}</div>
    <figcaption>
      <div class="steps" aria-live="polite">${slides}</div>
      <div class="controls" hidden>
        <button aria-label="Previous step">${arrow}</button>
        <div class="dots">${draw(count, i => `<button aria-label="Step ${i+1}"></button>`)}</div>
        <button aria-label="Next step">${arrow}</button>
      </div>
    </figcaption>
  </figure>`;
}

function sizes() {
  return `<figure class="sizes" aria-label="Board sizes">${[2, 3, 4].map((b, i) => {
    const side = b*b;
    const lines = spacing => draw(side / spacing - 1, j => {
      const u = (j + 1) * spacing;
      return `M${u} 0v${side}M0 ${u}h${side}`;
    });
    return `<div class="${colors[i]}">
      <svg aria-hidden="true" viewBox="0 0 ${side} ${side}" style="width:${side / 16 * 100}%">
        <rect class="wash" width="${side}" height="${side}"/>
        <rect fill="var(--accent)" width="${b}" height="${b}" opacity=".38"/>
        <path class="fine" d="${lines(1)}"/>
        <path class="heavy" d="M0 0H${side}V${side}H0Z${lines(b)}"/>
      </svg>
      <strong>${side} × ${side}</strong>${side*side} cells
    </div>`;
  }).join("")}</figure>`;
}

function buttons(group, labels, selected) {
  return `<div class="choices" role="group" aria-label="${group}">
    ${labels.map(label => `<button aria-pressed="${label === selected}">${label}</button>`).join("")}
  </div>`;
}

function pair(top, bottom) {
  const board = bands[top] + bands[bottom];
  const columns = new Set(Array.from(conflicts(board), i => i % 4));
  const result = columns.size ? `${columns.size} columns clash` : "All columns fit";
  return {
    board: grid(board, common(bands.A, bands.B) + common(bands.C, bands.D), true, true),
    status: `<span class="${columns.size ? "bad" : "good"}">${columns.size ? "✕" : "✓"} ${result}</span>`,
  };
}

function pairs() {
  const states = ["AC", "AD", "BC", "BD"].map(key => ({ key, ...pair(...key) }));
  const variants = name => states.map(s => view(s.key, s.key === "AC", s[name])).join("");
  return `<figure class="pairs" aria-label="Match two bands">
    <div class="board">${variants("board")}</div>
    <figcaption>
      <div>Top band${buttons("Top band", ["A", "B"], "A")}</div>
      <div>Bottom band${buttons("Bottom band", ["C", "D"], "C")}</div>
      <div role="status">${variants("status")}</div>
    </figcaption>
  </figure>`;
}

function tags(swap) {
  const replies = [0, 1, 2];
  [replies[0], replies[swap]] = [swap, 0];
  const y = i => 47 + 47 * i;
  const total = replies.reduce((sum, reply, i) => sum + (reply - i)**2, 0);
  return `<svg viewBox="0 0 400 170" aria-hidden="true">
    <text x="42" y="14">Request</text><text x="196" y="14">Reply</text>
    <text x="288" y="14">Error</text><text x="361" y="14">Square</text>
    ${replies.map((j, i) => `<g class="${colors[i]}">
      <path d="M59 ${y(i)} C116 ${y(i)} 121 ${y(j)} 175 ${y(j)}" fill="none" stroke="var(--accent)" stroke-width="2"/>
      <path d="M172 ${y(j)-4}l8 4-8 4" fill="var(--accent)"/>
      <circle cx="42" cy="${y(i)}" r="16" class="wash"/>
      <circle cx="196" cy="${y(j)}" r="16" class="wash"/>
      <text x="42" y="${y(i)+6}">${i}</text>
      <text x="196" y="${y(j)+6}">${j}</text>
      <text x="288" y="${y(j)+6}">${j > i ? "+" : ""}${j-i}</text>
      <text x="361" y="${y(j)+6}">${(j-i)**2}</text>
    </g>`).join("")}
  </svg>
  <div class="totals"><span>Error sum <strong>0</strong></span> <span>Sum of squares <strong>${total}</strong></span></div>`;
}

function offsets() {
  return `<figure class="offsets" aria-label="Compare two ways to count errors">
    <div role="status">${draw(3, i => view(i, i === 2, tags(i)))}</div>
    ${buttons("Swap two tags", ["No swap", "Swap 0 and 1", "Swap 0 and 2"], "Swap 0 and 2")}
  </figure>`;
}

function interpolation() {
  return `<figure class="plot blue">
    <svg role="img" aria-label="A line through (1, 5) and (2, 7) crosses the vertical axis at (0, 3)." viewBox="0 0 400 192">
      <path class="axis" d="M41 14v152h330"/>
      <path class="guide" d="M175 165V75H41M309 165V39H41"/>
      <path class="line" d="M41 111L361 25"/>
      ${[0, 1, 2].map(i => `<circle cx="${41+134*i}" cy="${111-36*i}" r="5"/>
        <text x="${41+134*i}" y="187">${i}</text>
        <text x="23" y="${116-36*i}">${3+2*i}</text>`).join("")}
      <text x="196" y="58">(1, 5)</text><text x="309" y="22">(2, 7)</text>
      <text x="85" y="137" class="answer">(0, 3)</text>
    </svg>
    <figcaption>5 − (7 − 5) = <strong>3</strong></figcaption>
  </figure>`;
}

function recovery() {
  const givens = common(...twoWays);
  return `<figure class="recovery" aria-label="Rule out a placement">
    <div class="solutions">${twoWays.map(board =>
      `<div>${grid(board, givens, false, false)}<span>Second cell = ${board[1]}</span></div>`
    ).join("")}</div>
    ${buttons("Second cell", ["Keep both", "Drop 3", "Drop 4"], "Keep both")}
    <output>2 solutions</output>
  </figure>`;
}

export const figures = { sizes, bands: pairs, offsets, interpolation, recovery };

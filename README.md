# Subexponential Sudoku

First formal subexponential-time algorithm for solving generalized Sudoku.

[Interactive walkthrough](https://sudoku.archiemckenzie.com/) · [Read on GitHub](docs/walkthrough.md) · [Lean proof](verification/Sudoku/Offset/OffsetSolver.lean)

<!-- credit -->
[Archie McKenzie](https://archiemckenzie.com) created this proof using a combination of GPT-6.2 Astra and Claude 5.2 Fable agents.

## Main theorem

Let $b$ be the side of a box. The grid has $b^2$ rows and $b^2$ columns, for a total of $N=b^4$ cells. Write $n=4N$, $L=\ln(n+16)$ and $D=\ln L$.

**One fixed deterministic machine works for all sizes and all clue patterns.** Let $W(b)$ be the largest number of steps it takes on any board of block side $b$. We count each transition of the multitape bit machine as one step. The proof gives

$$
\ln(1+W(b))=O\!\left(N\sqrt{\frac{D}{L}}\,\ln(2+D)\right)
\quad\text{and}\quad
\ln(1+W(b))=o\!\left(\frac{nD}{\sqrt L}\right).
$$

The count starts at the [encoded board](verification/Sudoku/SudokuBoardEncoding.lean) and ends when the machine halts. An unsatisfiable board produces a single false bit. Otherwise the machine writes a true bit and a [$b^6$-bit mask](verification/Sudoku/Offset/OffsetOutput.lean). The mask gives a solution that meets every clue and follows the [Sudoku rules](verification/Sudoku/Basic.lean).

[Solver theorems](verification/Sudoku/Offset/OffsetSolver.lean) · [Mathematical guide](docs/offset-algorithm.md) · [Rate comparison](verification/Sudoku/Offset/SimplexRateCompare.lean)

```lean
import Sudoku

-- Correctness and both runtime bounds
#check Sudoku.Frontier.Offset.solver

-- The guard and fallback
#check Sudoku.Frontier.Offset.solver_with_cutoff

-- One machine for every γ < 1/2
#check Sudoku.Frontier.Offset.uniform_below_half

-- The exact threshold
#check Sudoku.Frontier.Offset.cutoff_iff
```

### What improves

A placement covers four requirements, one each for the cell, row–digit, column–digit and box–digit. Covering all $4N$ requirements in at most $N$ moves forces an exact cover. This gives us a rank-four Set Cover problem.

[Koana, Kumabe and Nederlof, Theorem 1.1](https://arxiv.org/html/2612.05927v2#S1) gives a bound of order $nD/\sqrt L$ on the log of the runtime here. The ratio of the two scales is $\ln(2+D)/(4\sqrt D)$, which tends to zero. Lean proves the little-$o$ comparison with the explicit function. It does not check our reading of the paper.

The [uniform bound](verification/Sudoku/Offset/UniformSolver.lean) shows that this one machine also achieves $\ln(1+W(b))=o(n/L^\gamma)$ for every fixed $\gamma<1/2$. The [earlier fixed-digit construction](README.md#earlier-solvers) chooses a machine for each $\gamma$. These comparisons concern asymptotic guarantees. They establish neither optimality nor a practical speedup.

### How the offset solver works

[Walk through a small puzzle](docs/walkthrough.md) or follow the [full mathematical argument](docs/offset-algorithm.md).

The [recovery step](verification/Sudoku/RecoveryProgramRuntime.lean) takes at most $b^6+1$ feasibility tests, including the initial query. The bound covers each test.

**Scope and cutoff.** Below $b=2^{2^{138}}$ the machine uses [exhaustive search](verification/Sudoku/Offset/OffsetExhaust.lean) on each incoming mask. The [guard](verification/Sudoku/Offset/OffsetCutoff.lean) computes the switch with integer logarithms. It needs no table of solved boards. This finite range includes all practical board sizes. The proof uses classical choice. It gives no extracted executable or polynomial-space guarantee.

## Earlier solvers

**For every fixed real $\gamma<1/2$, there is a fixed primitive bit machine** whose worst-case running time $R(b)$ over all clue patterns satisfies

$$
\log(R(b)+1) = o\!\left(\frac{n}{L^\gamma}\right) \qquad (b\to\infty).
$$

The all-size theorem gives a machine and a constant $K_\gamma>0$ with $R(b)\leq\exp(K_\gamma(1+n/L^\gamma))$ for every $b$.

The [fixed-digit theorems](verification/Sudoku/Digits/DigitSolver.lean) remain available from the same import.

```lean
import Sudoku

#check Sudoku.Frontier.DigitSolver.strictly_below_half    -- strict asymptotic bound
#check Sudoku.Frontier.DigitSolver.raw_board_to_solution -- bound at every board size
#check Sudoku.Frontier.DigitSolver.fixed_digit_solver    -- bound at a specified digit count
```

The original theorem also remains available as `Sudoku.SubexponentialSolver.exists_subexponential_solver`. It establishes $\log(R(b)+1)=o(b^4)$ for one fixed solver. [Original subexponential solver](verification/Sudoku/SubexponentialSolver.lean)

### How the fixed-digit bound is obtained

The solver fixes a positive integer $k$ before reading a board. It uses $k$ digits to select a candidate for each cell. For that choice, the SAT width is at most $\max(3,2k)$ and the complete solver satisfies

$$
\log(R_k(b)+1) =
O_k\!\left(\frac{n(\log L)^2}{L^{k/(2k+6)}}\right).
$$

For example, two digits give width four and a denominator of $L^{1/5}$. Choosing $k$ so that $k/(2k+6)>\gamma$ absorbs the factor $(\log L)^2$ and gives the strict fixed-digit bound. The instruction table and constants can depend on that fixed choice of $k$. [Digit rates](verification/Sudoku/Digits/LeafRateDigits.lean) · [Fixed-digit solver](verification/Sudoku/Digits/DigitSolver.lean)

1. **Prepare the query.** Each clue-compatible placement covers four requirements. The program computes the integer container parameters from the encoded query and enumerates masks of retained placements. When the board is too small for the container schedule, the program emits a single mask. [Set-cover reduction](verification/Sudoku/SetCoverReduction.lean) · [Raw query program](verification/Sudoku/Digits/RawPreparation.lean)
2. **Encode each mask.** A finite program counts the candidates in each cell, numbers the digit variables, and writes the canonical CNF bit string consumed by the SAT program. Lean proves a polynomial instruction bound for this conversion for each fixed $k$. [Encoder and trace](verification/Sudoku/Digits/DigitWire.lean)
3. **Decide feasibility.** The batch program runs the encoder and fixed-width SAT solver on the emitted records. Its trace charges record parsing, copying, SAT execution, and workspace cleanup, including repeated records. [Batch execution](verification/Sudoku/Digits/DigitBatch.lean) · [Decision program](verification/Sudoku/Digits/DigitDecision.lean)
4. **Recover the solution.** The controller tests candidate deletions and keeps a deletion whenever the restricted board is still feasible. At most $b^6+1$ decision calls suffice, including the initial feasibility test. The primitive-machine bound covers board preparation, every adaptive call, and writing the result. [Recovery controller](verification/Sudoku/RecoveryProgramSudoku.lean) · [Digit solver recovery bound](verification/Sudoku/Digits/DigitRecovery.lean)

## Check the proof

Use Git, Python 3, and an elan-managed Lean installation on `PATH`. The wrapper also supports a toolchain at `.tools/lean`. From the repository root run

```sh
# Fetch and check the pinned SAT source
./scripts/setup

# Fetch compiled Mathlib dependencies
./scripts/lake exe cache get

# Build the solver and audit its transitive axioms
./scripts/verify-sudoku
```

The verification project pins Lean **4.34.1** and its dependency revisions. A cold build compiles the required upstream SAT proof modules. The verifier checks which axioms the solver theorems use. It allows only `propext`, `Classical.choice`, and `Quot.sound`. It writes the report to `verification/SUDOKU_REPORT.json` and logs to `verification/logs/`. [Audit targets](verification/VerifySudoku.lean) · [Dependency manifest](verification/lake-manifest.json)

`./scripts/lake build` builds the public solver target. `./scripts/verify-proof` audits the upstream SAT endpoints.

For a second check, you can replay the offset solver’s safe Lean declarations. The replay uses the same dependencies. The Python tests check small examples without Lean. They show how each marker alone can give a false positive.

```sh
./scripts/lake env lean --run ReplayOffset.lean
python3 -m unittest discover -s tests
```

## Website

The [site](https://sudoku.archiemckenzie.com/) is a static build. With Node.js 22.12 or later and Python 3, run the following from the repository root.

```sh
npm ci
npm start          # preview at http://127.0.0.1:4173
npm test           # rebuild and check the site and examples
npm run build      # write the static site to dist/
```

To deploy, serve the contents of `dist/` at the domain root.

Edit the title, subtitle, credit, theorem, verification steps and references here. Edit the illustrated story in [docs/walkthrough.md](docs/walkthrough.md). Its numbered list supplies the opening slides. The tables under the figure comments supply the 4×4 grids on both GitHub and the site. The build resolves relative links to the source revision on GitHub. Keep generated HTML out of Git.

## Repository layout

```text
docs/
  walkthrough.md           Illustrated introduction
  offset-algorithm.md      Mathematical guide and links to the proofs
site/                      Static site generator and interactive figures
scripts/
  setup                    Fetch the pinned SAT source
  lake                     Run Lake in verification/
  verify-sudoku            Build and audit the public Sudoku solver
  verify-proof             Audit the upstream SAT theorems
verification/
  Sudoku.lean              Public import
  Sudoku/                  Board semantics, cover reduction, SAT and recovery
    Offset/                Offset solver, cutoff and exhaustive search
    Digits/                Fixed-digit programs and worst-case bounds
  VerifySudoku.lean         Sudoku theorem audit targets
  ReplayOffset.lean         Optional second kernel pass
  Verify.lean               Upstream theorem audit targets
  OAI -> ../upstream/openai-math/lean/OAI
upstream/
  openai-math.SOURCE.json   Pinned source revision
```

The SAT implementation is pinned to commit `231fff3d84657fd4e36282e32c099d048bbe6b68` of `openai/math`. The setup script fetches its source and licenses and the verification scripts check the revision. Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. [Upstream SAT source](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68)

## References

- OpenAI. [The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf). October 25, 2026.
- Tomohiro Koana, Soh Kumabe, and Jesper Nederlof. [Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers](https://arxiv.org/html/2612.05927v2#S1). arXiv:2612.05927v2, December 4, 2026.
- Lin Chen, Yuchen Mao, and Guochuan Zhang. [Refuting the Set Cover Conjecture via Decision Sparsification](https://arxiv.org/abs/2612.05587). arXiv:2612.05587, December 3, 2026.
- Takayuki Yato and Takahiro Seta. [Complexity and Completeness of Finding Another Solution and Its Application to Puzzles](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p). IEICE Transactions on Fundamentals, E86-A(5), 1052–1060, May 2003.

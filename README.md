# Subexponential Sudoku

A Lean formalization of a deterministic worst-case subexponential-time algorithm for generalized Sudoku. The machine reads a board with clues and writes either a valid completion or a rejection flag.

**This is the first formalized worst-case subexponential-time algorithm for generalized Sudoku.**

[Archie McKenzie](https://archiemckenzie.com) created this proof using a combination of GPT-6.2 Astra and Claude 5.2 Fable agents.

## Main theorem

For block side $b$, the board has $N=b^4$ cells and $b^2$ symbols. Write $n=4N$ for the number of exact-cover requirements and $L=\log(n+16)$. **For every fixed real $\gamma<1/2$, there is a fixed primitive bit machine** whose worst-case running time $R(b)$ over all clue patterns satisfies

$$
\log(R(b)+1) = o\!\left(\frac{n}{L^\gamma}\right) \qquad (b\to\infty).
$$

The theorem also gives subexponential time in $N$ for every such $\gamma$. The all-size theorem gives a machine and a constant $K_\gamma>0$ with $R(b)\leq\exp(K_\gamma(1+n/L^\gamma))$ for every $b$. On a satisfiable board, the machine writes an acceptance flag followed by a $b^6$-bit placement mask representing a completion that meets every clue and the row, column, and block rules. On an unsatisfiable board it writes a rejection flag. [Board encoding](verification/Sudoku/SudokuBoardEncoding.lean) · [Sudoku rules](verification/Sudoku/Basic.lean)

All three quantitative results are available through the public import. [Solver theorems](verification/Sudoku/Digits/DigitSolver.lean)

```lean
import Sudoku

#check Sudoku.Frontier.DigitSolver.strictly_below_half    -- strict asymptotic bound
#check Sudoku.Frontier.DigitSolver.raw_board_to_solution -- bound at every board size
#check Sudoku.Frontier.DigitSolver.fixed_digit_solver    -- bound at a specified digit count
```

The original theorem also remains available as `Sudoku.SubexponentialSolver.exists_subexponential_solver`. It establishes $\log(R(b)+1)=o(b^4)$ for one fixed solver. [Original subexponential solver](verification/Sudoku/SubexponentialSolver.lean)

## How the running time is obtained

The solver fixes a positive integer $k$ before reading a board. It uses $k$ digits to select a candidate for each cell. For that choice, the SAT width is at most $\max(3,2k)$ and the complete solver satisfies

$$
\log(R_k(b)+1) =
O_k\!\left(\frac{n(\log L)^2}{L^{k/(2k+6)}}\right).
$$

For example, two digits give width four and a denominator of $L^{1/5}$. Choosing $k$ so that $k/(2k+6)>\gamma$ absorbs the factor $(\log L)^2$ and gives the strict bound above. The instruction table and constants can depend on that fixed choice of $k$. [Digit rates](verification/Sudoku/Digits/LeafRateDigits.lean) · [Fixed-digit solver](verification/Sudoku/Digits/DigitSolver.lean)

1. **Prepare the query.** Each clue-compatible placement covers four requirements. The program computes the integer container parameters from the encoded query and enumerates masks of retained placements. When the board is too small for the container schedule, the program emits a single mask. [Set-cover reduction](verification/Sudoku/SetCoverReduction.lean) · [Raw query program](verification/Sudoku/Digits/RawPreparation.lean)
2. **Encode each mask.** A finite program counts the candidates in each cell, numbers the digit variables, and writes the canonical CNF bit string consumed by the SAT program. Lean proves a polynomial instruction bound for this conversion for each fixed $k$. [Encoder and trace](verification/Sudoku/Digits/DigitWire.lean)
3. **Decide feasibility.** The batch program runs the encoder and fixed-width SAT solver on the emitted records. Its trace charges record parsing, copying, SAT execution, and workspace cleanup, including repeated records. [Batch execution](verification/Sudoku/Digits/DigitBatch.lean) · [Decision program](verification/Sudoku/Digits/DigitDecision.lean)
4. **Recover the solution.** The controller tests candidate deletions and keeps a deletion whenever the restricted board is still feasible. At most $b^6+1$ decision calls suffice, including the initial feasibility test. The primitive-machine bound covers board preparation, every adaptive call, and writing the result. [Recovery controller](verification/Sudoku/RecoveryProgramSudoku.lean) · [Digit solver recovery bound](verification/Sudoku/Digits/DigitRecovery.lean)

## Check the proof

Use Git, Python 3, and an elan-managed Lean installation on `PATH`. The wrapper also supports a toolchain at `.tools/lean`. From the repository root run

```sh
./scripts/setup                 # fetch and check the pinned upstream SAT source
./scripts/lake exe cache get    # fetch compiled Mathlib dependencies
./scripts/verify-sudoku         # build the public solver and audit its transitive axioms
```

The verification project pins Lean **4.34.1** and its dependency revisions. A cold build compiles the required upstream SAT proof modules. The verifier audits the closed solver theorems and permits only `propext`, `Classical.choice`, and `Quot.sound`. It writes the report to `verification/SUDOKU_REPORT.json` and logs to `verification/logs/`. [Audit targets](verification/VerifySudoku.lean) · [Dependency manifest](verification/lake-manifest.json)

`./scripts/lake build` builds the public solver target. `./scripts/verify-proof` separately audits the upstream SAT endpoints.

## Repository layout

```text
scripts/
  setup                    Fetch the pinned SAT source
  lake                     Run Lake in verification/
  verify-sudoku            Build and audit the public Sudoku solver
  verify-proof             Audit the upstream SAT theorems
verification/
  Sudoku.lean              Public import
  Sudoku/                  Board semantics, cover reduction, SAT and recovery
    Digits/                Fixed-digit programs and worst-case bounds
  VerifySudoku.lean         Sudoku theorem audit targets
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

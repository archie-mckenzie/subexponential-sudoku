# Subexponential Sudoku

A Lean formalization of a deterministic worst-case subexponential-time algorithm for generalized Sudoku.

The machine reads a board with clues and writes either a valid completion or a rejection flag.

[Archie McKenzie](https://archiemckenzie.com) created this proof using a combination of GPT-6.2 Astra and Claude 5.2 Fable agents.

## Main theorem

Import `Sudoku`. The result is [`Sudoku.Frontier.Offset.solver`](verification/Sudoku/Offset/OffsetSolver.lean).

A board with $b \times b$ boxes has $b^2$ rows, $b^2$ columns and $N=b^4$ cells. For a standard Sudoku, $b=3$ and $N=81$.

Let $W(b)$ be the largest number of steps the solver takes on a board of that size. We allow any pattern of clues. Write $L=\ln(4N+16)$ and $D=\ln L$. Lean proves that

$$
\ln(1+W(b))=O\!\left(N\sqrt{\frac{D}{L}}\,\ln(2+D)\right).
$$

The [original proof](verification/Sudoku/SubexponentialSolver.lean) gave a running time of $2^{o(N)}$. In other words, the exponent per cell tends to zero as the board grows. Divide the new bound by $N$ to see how fast that fraction must shrink.

The solver reads the [encoded board](verification/Sudoku/SudokuBoardEncoding.lean). If no solution exists, it writes a single false bit. Otherwise it writes a true bit followed by a $b^6$-bit mask for one [valid completion](verification/Sudoku/Basic.lean). The mask has one bit for each cell and digit pair.

We count every step of the deterministic bit machine. This includes reading the clues, testing each deletion and writing the last bit.

### How the running time improved

[PR #1](https://github.com/archie-mckenzie/subexponential-sudoku/pull/1) let us pick a target $\gamma<1/2$ and then [choose a solver](verification/Sudoku/Digits/DigitSolver.lean) to meet it. A tighter bound could take more digits per choice. That changes the program.

[PR #2](https://github.com/archie-mckenzie/subexponential-sudoku/pull/2) fixes the program first. Its offset solver uses the layout of the boxes to group choices by rows. The [same solver](verification/Sudoku/Offset/UniformSolver.lean) meets this bound for **every** fixed $\gamma<1/2$.

$$
\ln(1+W(b))=o\!\left(\frac{4N}{L^\gamma}\right).
$$

The little $o$ describes a ratio. Divide the left side by the term in parentheses and the result tends to zero. This holds for $0.4$, $0.49$ and $0.499$ without changing a single instruction. It leaves the endpoint $\gamma=1/2$ open.

We can also treat Sudoku as a general Set Cover problem. Each placement covers four requirements. For sets of size four, Theorem 1.1 of [Koana, Kumabe and Nederlof](#references) gives a bound of order $4ND/\sqrt L$ on log running time. Divide the new bound by that one and we get

$$
\frac{N\sqrt{D/L}\,\ln(2+D)}{4ND/\sqrt L}
=\frac{\ln(2+D)}{4\sqrt D}\longrightarrow 0.
$$

The new bound on the exponent thus shrinks as a fraction of the Set Cover bound. Lean [checks the comparison](verification/Sudoku/Offset/SimplexRateCompare.lean) with this explicit function. Applying the published theorem to Sudoku is a separate step outside Lean.

**What this means for a real puzzle.** Below [the cutoff](verification/Sudoku/Offset/OffsetCutoff.lean) $b=2^{2^{138}}$, the solver uses [exhaustive search](verification/Sudoku/Offset/OffsetExhaust.lean). That includes every practical board size. The improvement is in the worst-case bound as $b$ grows.

## Proof structure

1. **Reduce the choices.** Placing a digit fills a cell and uses that digit in a row, a column and a box. We have $4N$ requirements and room for $N$ placements. Each must cover four new requirements. The solver builds smaller lists of allowed placements. Each solution survives in at least one list.
2. **Work in bands.** Fill $b$ rows at a time. A standard Sudoku has three such bands. Each band contains whole boxes, so we can check the row and box rules within it. To join the bands, we only need to check that each digit appears once in each column.
3. **Share work without mixing up answers.** Several requests for a column and digit can share a row of a matrix. Two markers keep track of which answers belong to which requests. The first checks a bit string. The second uses an offset to turn each remaining error into a square in the exponent. Errors of $+2$ and $-2$ would cancel, but their squares add to $8$. Only correct matches leave the exponent unchanged.
4. **Split the sum.** One coefficient in a sum of squared determinants counts the valid ways to join bands. The solver finds it by interpolation. At special points, the solver accounts for errors and splits the work into pairs of smaller sums. We multiply the two answers, but the times to compute them add. Sharing rows keeps the degree low, which limits how many terms we need. Modular arithmetic lets us test whether the count is zero.
5. **Recover one solution.** Try deleting each placement. Keep the deletion if a solution still exists. In the end every remaining placement is essential. Including the first test, this takes at most $b^6+1$ calls.

The [mathematical guide](docs/offset-algorithm.md) derives the two markers and the cost of each split.

| Part | Lean source |
| --- | --- |
| Board and cover reduction | [Basic](verification/Sudoku/Basic.lean), [SetCoverReduction](verification/Sudoku/SetCoverReduction.lean) |
| Sparse lists of placements | [OffsetPre](verification/Sudoku/Offset/OffsetPre.lean), [OffsetPreHeavy](verification/Sudoku/Offset/OffsetPreHeavy.lean) |
| Bands and column requests | [OffsetCatalog](verification/Sudoku/Offset/OffsetCatalog.lean), [SimplexBandCatalog](verification/Sudoku/Offset/SimplexBandCatalog.lean) |
| The two markers | [SimplexOffset](verification/Sudoku/Offset/SimplexOffset.lean), [SimplexOffsetPayload](verification/Sudoku/Offset/SimplexOffsetPayload.lean) |
| Interpolation and degree | [SimplexSizeDegree](verification/Sudoku/Offset/SimplexSizeDegree.lean), [OffsetModuli](verification/Sudoku/Offset/OffsetModuli.lean) |
| Running time | [SimplexRateSharp](verification/Sudoku/Offset/SimplexRateSharp.lean), [SimplexRateCompare](verification/Sudoku/Offset/SimplexRateCompare.lean), [UniformSolver](verification/Sudoku/Offset/UniformSolver.lean) |
| Recovery and final machine | [RecoveryProgramRuntime](verification/Sudoku/RecoveryProgramRuntime.lean), [OffsetOutput](verification/Sudoku/Offset/OffsetOutput.lean), [OffsetSolver](verification/Sudoku/Offset/OffsetSolver.lean) |

## Check the proof

Use Git, Python 3 and an elan-managed Lean installation on `PATH`. The wrapper also accepts a toolchain at `.tools/lean`. Run these commands from the repository root.

```sh
./scripts/setup                 # fetch and check the pinned SAT source
./scripts/lake exe cache get    # fetch compiled Mathlib dependencies
./scripts/verify-sudoku         # build and audit the solver
```

The project pins Lean **4.34.1** and the [dependency revisions](verification/lake-manifest.json). The [audit](verification/VerifySudoku.lean) checks 13 declarations, including these four for the new solver.

```lean
import Sudoku

#print axioms Sudoku.Frontier.Offset.solver
#print axioms Sudoku.Frontier.Offset.solver_with_cutoff
#print axioms Sudoku.Frontier.Offset.uniform_below_half
#print axioms Sudoku.Frontier.Offset.cutoff_iff
```

The verifier allows only `propext`, `Classical.choice` and `Quot.sound`. It writes the report to `verification/SUDOKU_REPORT.json` and logs to `verification/logs/`. The proof establishes that the machine exists. It gives no extracted executable or polynomial space bound.

For a second check, [replay the proof](verification/ReplayOffset.lean) and run the small examples. The tests include cases where either marker alone would accept a wrong answer.

```sh
./scripts/lake env lean --run ReplayOffset.lean
python3 -m unittest discover -s tests
```

## Repository layout

```text
README.md                   Source for the website
site/                       Page template, Sudoku diagram and build scripts
docs/
  offset-algorithm.md       Derivation of the algorithm and running time
scripts/
  setup                     Fetch the pinned SAT source
  lake                      Run Lake in verification/
  verify-sudoku             Build and audit the Sudoku solver
  verify-proof              Audit the upstream SAT theorems
verification/
  Sudoku.lean               Public import
  Sudoku/                   Board rules, cover reduction, SAT and recovery
    Offset/                 Offset solver, cutoff and exhaustive search
    Digits/                 Fixed-digit solvers and running time bounds
  VerifySudoku.lean         Sudoku theorem audit targets
  ReplayOffset.lean         Optional second kernel pass
  Verify.lean               Upstream theorem audit targets
  OAI -> ../upstream/openai-math/lean/OAI
upstream/
  openai-math.SOURCE.json   Pinned source revision
```

The [setup script](scripts/setup) fetches the [upstream SAT source](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68) and its licenses. The verification scripts check the [pinned revision](upstream/openai-math.SOURCE.json).

## References

- OpenAI. [The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf). October 25, 2026.
- Tomohiro Koana, Soh Kumabe, and Jesper Nederlof. [Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers](https://arxiv.org/html/2612.05927v2#S1). arXiv:2612.05927v2, December 4, 2026.
- Lin Chen, Yuchen Mao, and Guochuan Zhang. [Refuting the Set Cover Conjecture via Decision Sparsification](https://arxiv.org/abs/2612.05587). arXiv:2612.05587, December 3, 2026.
- Takayuki Yato and Takahiro Seta. [Complexity and Completeness of Finding Another Solution and Its Application to Puzzles](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p). IEICE Transactions on Fundamentals, E86-A(5), 1052–1060, May 2003.

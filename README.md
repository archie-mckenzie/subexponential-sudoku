# Subexponential Sudoku

A Lean formalization of a deterministic subexponential-time algorithm for
generalized Sudoku, including decision and recovery of one solution.

**This is the first known formalization of a worst-case subexponential-time
algorithm for generalized Sudoku.**

[Archie McKenzie](https://archiemckenzie.com) created this proof using a combination of GPT-6.2 Astra and Claude 5.2 Fable agents.

## Main theorem

Import `Sudoku`. The result is
[`Sudoku.Frontier.Offset.solver`](verification/Sudoku/Offset/OffsetSolver.lean).

For block side $b$, the board has $N=b^4$ cells and $b^2$ symbols. The theorem
provides **one fixed primitive bit machine**. Its worst-case runtime $W(b)$
is the maximum number of transitions over all clue patterns of that size.
For $L=\ln(4N+16)$ and $D=\ln L$, the bound is

$$
\ln(1+W(b))=O\!\left(N\sqrt{\frac{D}{L}}\,\ln(2+D)\right).
$$

On the [encoded board](verification/Sudoku/SudokuBoardEncoding.lean), the machine
halts with either a rejection flag for an unsatisfiable board or an acceptance
flag followed by a $b^6$-bit placement mask representing a valid completion.
[Sudoku validity](verification/Sudoku/Basic.lean) is defined by the clues and the
ordinary row, column, and block rules.

The offset algorithm uses sparsification, band enumeration, and coefficient
evaluation. The runtime bound includes input preprocessing, all decision
calls during solution recovery, and the final output. The closed theorem
has no decision-oracle, source-execution, or runtime premise. It proves
decision and recovery of one solution. Executable extraction and a
polynomial-space bound are separate questions.

### How the running time improved

The [original theorem](verification/Sudoku/SubexponentialSolver.lean) gives
a worst-case runtime of $2^{o(N)}$. For each fixed $\gamma<1/2$, the
[fixed-digit construction](verification/Sudoku/Digits/DigitSolver.lean) in
[PR #1](https://github.com/archie-mckenzie/subexponential-sudoku/pull/1)
provides a machine whose digit count can depend on $\gamma$.

The [offset solver](verification/Sudoku/Offset/UniformSolver.lean) in
[PR #2](https://github.com/archie-mckenzie/subexponential-sudoku/pull/2)
satisfies the same family of bounds with **one fixed machine**. Its program,
output tape, and worst-case runtime $W$ are independent of $\gamma$. For every
fixed $\gamma<1/2$,

$$
\ln(1+W(b))=o\!\left(\frac{4N}{L^\gamma}\right).
$$

The theorem leaves the endpoint $\gamma=1/2$ open.

The Sudoku reduction gives a Set Cover instance with $4N$ requirements and
sets of size four. For this instance, Theorem 1.1 of
[Koana, Kumabe, and Nederlof](#references) gives a bound of order
$4ND/\sqrt L$ on the logarithm of the runtime. The ratio of the two exponent
bounds tends to zero.

$$
\frac{N\sqrt{D/L}\,\ln(2+D)}{4ND/\sqrt L}
=\frac{\ln(2+D)}{4\sqrt D}\longrightarrow 0.
$$

Lean proves the [strict comparison](verification/Sudoku/Offset/SimplexRateCompare.lean)
$\ln(1+W(b))=o(4ND/\sqrt L)$. The application of the published Set Cover
theorem is external to the formalization.

Below the [cutoff](verification/Sudoku/Offset/OffsetCutoff.lean)
$b=2^{2^{138}}$, the machine uses
[exhaustive search](verification/Sudoku/Offset/OffsetExhaust.lean) on each
input mask. This finite range includes all practical board sizes. The
improvement concerns the asymptotic worst-case bound.

## Proof structure

1. Reduce Sudoku to a cover of its $4N$ requirements by at most $N$
   clue-compatible four-element placement sets. Sparsify the family so that
   each solution survives in at least one subfamily.
2. Enumerate the fillings of each band of $b$ rows satisfying the row and
   block rules. A tuple of band fillings is a solution exactly when it covers
   each column–digit pair once.
3. Encode the column–digit requests in a sum of squared determinants.
   Several requests can share a row of the encoding matrix. The first marker
   fixes the output word. The second uses an integer offset. Each remaining
   mismatch adds a positive square to the exponent, so errors cannot cancel.
   The specified coefficient counts exactly the valid tuples.
4. Evaluate the coefficient by recursive interpolation. The degree bound
   limits the number of terms at each split. After expansion, each term is
   a product of two independent sums. Modular tests determine whether the
   coefficient is zero.
5. Recover a solution by deleting candidates whenever feasibility is
   preserved. The same decision bound covers all query masks, and at most
   $b^6+1$ decision calls are needed.

The [mathematical guide](docs/offset-algorithm.md) derives the offset identity
and the cost of each recursive split.

| Part | Lean source |
| --- | --- |
| Sudoku rules and cover reduction | [Basic](verification/Sudoku/Basic.lean), [SetCoverReduction](verification/Sudoku/SetCoverReduction.lean) |
| Sparsification and degree reduction | [OffsetPre](verification/Sudoku/Offset/OffsetPre.lean), [OffsetPreHeavy](verification/Sudoku/Offset/OffsetPreHeavy.lean) |
| Band fillings and column constraints | [OffsetCatalog](verification/Sudoku/Offset/OffsetCatalog.lean), [SimplexBandCatalog](verification/Sudoku/Offset/SimplexBandCatalog.lean) |
| Offset encoding and coefficient extraction | [SimplexOffset](verification/Sudoku/Offset/SimplexOffset.lean), [SimplexOffsetPayload](verification/Sudoku/Offset/SimplexOffsetPayload.lean) |
| Interpolation and modular evaluation | [SimplexSizeDegree](verification/Sudoku/Offset/SimplexSizeDegree.lean), [OffsetModuli](verification/Sudoku/Offset/OffsetModuli.lean) |
| Runtime and uniform bounds | [SimplexRateSharp](verification/Sudoku/Offset/SimplexRateSharp.lean), [SimplexRateCompare](verification/Sudoku/Offset/SimplexRateCompare.lean), [UniformSolver](verification/Sudoku/Offset/UniformSolver.lean) |
| Recovery and final machine | [RecoveryProgramRuntime](verification/Sudoku/RecoveryProgramRuntime.lean), [OffsetOutput](verification/Sudoku/Offset/OffsetOutput.lean), [OffsetSolver](verification/Sudoku/Offset/OffsetSolver.lean) |

## Check the proof

The build requires Git, Python 3, and an elan-managed Lean installation on
`PATH`. The wrapper also supports an existing toolchain at `.tools/lean`.

Run the following commands from the repository root.

```sh
./scripts/setup                 # fetch and check the pinned upstream SAT source
./scripts/lake exe cache get    # fetch compiled Mathlib dependencies
./scripts/verify-sudoku         # build the solver and audit its transitive axioms
```

The toolchain is pinned to Lean **4.34.1**.
[`verification/lake-manifest.json`](verification/lake-manifest.json) pins the
dependency revisions. Existing build caches are reused. A cold build also
compiles the required upstream SAT proof modules.

The [audit](verification/VerifySudoku.lean) checks 13 declarations. These
include the following closed theorems for the offset solver.

```lean
import Sudoku

#print axioms Sudoku.Frontier.Offset.solver
#print axioms Sudoku.Frontier.Offset.solver_with_cutoff
#print axioms Sudoku.Frontier.Offset.uniform_below_half
#print axioms Sudoku.Frontier.Offset.cutoff_iff
```

Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Any
additional axiom, including `sorryAx`, fails the check. The generated report
is `verification/SUDOKU_REPORT.json`, with logs under `verification/logs/`.
Both are local build outputs.

`./scripts/lake build` builds the same public solver target.
`./scripts/verify-proof` separately audits the upstream SAT endpoints.
The optional [kernel replay](verification/ReplayOffset.lean) checks the
offset solver against its dependencies. The Python tests include small
instances where either marker alone gives a false positive.

```sh
./scripts/lake env lean --run ReplayOffset.lean
python3 -m unittest discover -s tests
```

## Repository layout

```text
README.md                   Source for the website
site/                       Page template, Sudoku diagram, and build scripts
docs/
  offset-algorithm.md       Mathematical construction and runtime analysis
scripts/
  setup                     Fetch the pinned SAT source
  lake                      Run Lake in verification/
  verify-sudoku             Build and audit the closed Sudoku solver
  verify-proof              Optional upstream SAT audit
tests/                      Small instances and marker checks
verification/
  lean-toolchain
  lakefile.lean
  lake-manifest.json
  Sudoku.lean               Single public import
  Sudoku/                   Board semantics, cover reduction, SAT, and recovery
    Digits/                 Fixed-digit solvers and runtime bounds
    Offset/                 Offset solver, cutoff, and exhaustive search
  VerifySudoku.lean         Sudoku theorem audit targets
  ReplayOffset.lean         Optional second kernel pass
  Verify.lean               Upstream theorem audit targets
  OAI -> ../upstream/openai-math/lean/OAI
upstream/
  openai-math.SOURCE.json   Source revision and checkout instructions
```

The SAT implementation comes from [openai/math](https://github.com/openai/math)
at commit [`231fff3d84657fd4e36282e32c099d048bbe6b68`](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68).
[`scripts/setup`](scripts/setup) fetches the source and licenses unchanged.
The verification scripts check the [pinned revision](upstream/openai-math.SOURCE.json)
again. Mathlib is pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Git ignores the upstream checkout, `.tools/`, `.lake/`, logs, and generated
reports.

## References

- OpenAI. [The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf). October 25, 2026.
- Tomohiro Koana, Soh Kumabe, and Jesper Nederlof. [Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers](https://arxiv.org/html/2612.05927v2#S1). arXiv:2612.05927v2, December 4, 2026.
- Lin Chen, Yuchen Mao, and Guochuan Zhang. [Refuting the Set Cover Conjecture via Decision Sparsification](https://arxiv.org/abs/2612.05587). arXiv:2612.05587, December 3, 2026.
- Takayuki Yato and Takahiro Seta. [Complexity and Completeness of Finding Another Solution and Its Application to Puzzles](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p). IEICE Transactions on Fundamentals, E86-A(5), 1052–1060, May 2003.

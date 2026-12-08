# Subexponential Sudoku

A Lean formalization of a deterministic subexponential-time algorithm for
generalized Sudoku, including decision and recovery of one solution.

**This is the first formalized worst-case subexponential-time algorithm for generalized sudoku.**

[Archie McKenzie](https://archiemckenzie.com) created this proof using a combination of GPT-6.2 Astra and Claude 5.2 Fable agents.

Citations:

- OpenAI. [The Exponential Time Hypothesis is False](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf). October 25, 2026.
- Tomohiro Koana, Soh Kumabe, and Jesper Nederlof. [Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers](https://arxiv.org/html/2612.05927v2#S1). arXiv:2612.05927v2, December 4, 2026.
- Lin Chen, Yuchen Mao, and Guochuan Zhang. [Refuting the Set Cover Conjecture via Decision Sparsification](https://arxiv.org/abs/2612.05587). arXiv:2612.05587, December 3, 2026.
- Takayuki Yato and Takahiro Seta. [Complexity and Completeness of Finding Another Solution and Its Application to Puzzles](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p). IEICE Transactions on Fundamentals, E86-A(5), 1052–1060, May 2003.

## Main theorem

Import `Sudoku`. The result is
[`Sudoku.SubexponentialSolver.exists_subexponential_solver`](verification/Sudoku/SubexponentialSolver.lean).

For block side `b`, the board has `N = b^4` cells and `b^2` symbols. The theorem
provides **one fixed primitive bit machine** and a uniform runtime `R` such that

```text
log(R(b) + 1) = o(b^4),     equivalently R = 2^o(N).
```

On the [encoded board](verification/Sudoku/SudokuBoardEncoding.lean), the machine
halts with either a rejection flag for an unsatisfiable board or an acceptance
flag followed by a `b^6`-bit placement mask representing a valid completion.
[Sudoku validity](verification/Sudoku/Basic.lean) is defined by the clues and the
ordinary row, column, and block rules.

The bound includes input preprocessing, sparsification, CNF construction,
serialization, SAT execution, and every solution-recovery query, including
copying and workspace cleanup. The closed theorem has no decision-oracle,
source-execution, or runtime premise. It proves decision and recovery of one
solution; exact counting and a polynomial-space bound are separate questions.

## Proof structure

1. Reduce Sudoku to a cover of its `4N` requirements by at most `N`
   clue-compatible four-element placement sets.
2. Use canonical covers and a checked container construction to sparsify the
   candidate family with computable integer parameters.
3. Encode each retained family as a width-three CNF and execute the pinned
   upstream subexponential SAT program.
4. Recover a solution by deleting candidates whenever bounded-cover feasibility
   is preserved. The same decision bound covers all query masks, and at most
   `b^6 + 1` decision calls are needed.
5. Compose the native bit programs and prove the complete machine's runtime.

| Part | Lean source |
| --- | --- |
| Sudoku rules and cover reduction | [Basic](verification/Sudoku/Basic.lean), [Encoding](verification/Sudoku/Encoding.lean), [SetCoverReduction](verification/Sudoku/SetCoverReduction.lean) |
| Canonical covers and sparsification | [CanonicalCover](verification/Sudoku/CanonicalCover.lean), [GreedyContainers](verification/Sudoku/GreedyContainers.lean), [SetCoverSparsification](verification/Sudoku/SetCoverSparsification.lean), [SmallFamilyEnumeration](verification/Sudoku/SmallFamilyEnumeration.lean) |
| Width-three SAT encoding | [SparseCoverCNF](verification/Sudoku/SparseCoverCNF.lean), [SparseCoverApplication](verification/Sudoku/SparseCoverApplication.lean) |
| Parameter schedule and runtime | [ComputableContainerSchedule](verification/Sudoku/ComputableContainerSchedule.lean), [DecisionPreprocessingRuntime](verification/Sudoku/DecisionPreprocessingRuntime.lean) |
| Executing SAT and decision backend | [SATSourceExecution](verification/Sudoku/SATSourceExecution.lean), [NativeSudokuDecision](verification/Sudoku/NativeSudokuDecision.lean) |
| Recovery and final machine | [RecoveryProgramSudoku](verification/Sudoku/RecoveryProgramSudoku.lean), [SudokuSolverPipeline](verification/Sudoku/SudokuSolverPipeline.lean), [SubexponentialSolver](verification/Sudoku/SubexponentialSolver.lean) |

## Check the proof

Requirements: Git, Python 3, and an elan-managed Lean installation on `PATH`.
The wrapper also supports an existing toolchain at `.tools/lean`.

From the repository root:

```sh
./scripts/setup                 # fetch and check the pinned upstream SAT source
./scripts/lake exe cache get    # fetch compiled Mathlib dependencies
./scripts/verify-sudoku         # build the solver and audit its transitive axioms
```

The toolchain is pinned to Lean **4.34.1**, and `verification/lake-manifest.json`
pins the dependency revisions. Existing build caches are reused. A cold build
also compiles the required upstream SAT proof modules.

The audit checks both closed endpoints:

```lean
#print axioms Sudoku.SubexponentialSolver.exists_uniform_decision_backend
#print axioms Sudoku.SubexponentialSolver.exists_subexponential_solver
```

Only `propext`, `Classical.choice`, and `Quot.sound` are permitted; `sorryAx` or
any additional axiom fails the check. The generated report is
`verification/SUDOKU_REPORT.json`, with logs under `verification/logs/`.
Both are local build outputs. `./scripts/lake build` builds the same public
solver target; `./scripts/verify-proof` separately audits the upstream SAT
endpoints.

## Repository layout

```text
README.md
scripts/
  setup                    Fetch the pinned SAT source
  lake                     Run Lake in verification/
  verify-sudoku            Build and audit the closed Sudoku solver
  verify-proof             Optional upstream SAT audit
verification/
  lean-toolchain
  lakefile.lean
  lake-manifest.json
  Sudoku.lean              Single public import
  Sudoku/                  277 modules in the final solver's import closure
  VerifySudoku.lean         Two closed theorem audit targets
  Verify.lean               Upstream theorem audit targets
  OAI -> ../upstream/openai-math/lean/OAI
upstream/
  openai-math.SOURCE.json   Source revision and checkout instructions
```

The SAT implementation comes from [openai/math](https://github.com/openai/math)
at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`. Its source and licenses
are fetched unchanged by `scripts/setup`; the exact source is checked again
by the verification scripts. Mathlib is pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The downloaded upstream checkout, `.tools/`, `.lake/`, logs, and generated
reports are ignored by Git.

import Sudoku.SubexponentialSolver

/-! Public entry point for the subexponential-time Sudoku solver.

`Sudoku.SubexponentialSolver.exists_subexponential_solver` fixes one primitive
machine that decides every encoded generalized Sudoku board and recovers a
solution when one exists. Its runtime `R` satisfies `log(R(b) + 1) = o(b^4)`.
The imported proof includes native preprocessing, the pinned upstream SAT
program, and solution recovery.
-/

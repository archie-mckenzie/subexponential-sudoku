import Sudoku.SubexponentialSolver
import Sudoku.Digits.DigitSolver
import Sudoku.Offset.UniformSolver

/-! Public entry point for generalized Sudoku decision and solution recovery.

`Sudoku.Frontier.Offset.solver` bounds the maximum number of primitive
transitions from the encoded board through rejection or solution recovery.
For N = b⁴, L = log(4N + 16) and D = log L, its log runtime is
O(N √(D/L) log(2 + D)). `Sudoku.Frontier.Offset.solver_with_cutoff` also
identifies the guard and exhaustive search used below the cutoff.
`Sudoku.Frontier.Offset.uniform_below_half` proves the fixed-digit rates
simultaneously for a single machine.

`Sudoku.Frontier.DigitSolver.raw_board_to_solution` gives a fixed primitive
machine for each real γ < 1/2, with a uniform all-size bound on transitions.
`Sudoku.Frontier.DigitSolver.strictly_below_half` gives the strict asymptotic
saving. The original solver is available as
`Sudoku.SubexponentialSolver.exists_subexponential_solver`.
-/

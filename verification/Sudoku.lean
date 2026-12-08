import Sudoku.SubexponentialSolver
import Sudoku.Digits.DigitSolver

/-! Public entry point for generalized Sudoku decision and solution recovery.

`Sudoku.Frontier.DigitSolver.raw_board_to_solution` gives a fixed primitive
machine for each real γ < 1/2, with a uniform all-size bound on transitions.
`Sudoku.Frontier.DigitSolver.strictly_below_half` gives the strict asymptotic
saving. The original solver is available as
`Sudoku.SubexponentialSolver.exists_subexponential_solver`.
-/

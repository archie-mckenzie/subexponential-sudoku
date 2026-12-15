import Sudoku

/-! These closed endpoints audit their full transitive axiom dependencies. -/

#print axioms Sudoku.SubexponentialSolver.exists_uniform_decision_backend
#print axioms Sudoku.SubexponentialSolver.exists_subexponential_solver

#print axioms Sudoku.Frontier.RawPreparation.query_source
#print axioms Sudoku.Frontier.DigitWire.program_trace
#print axioms Sudoku.Frontier.DigitSolver.fixed_digit_solver
#print axioms Sudoku.Frontier.DigitSolver.raw_board_to_solution
#print axioms Sudoku.Frontier.DigitSolver.strictly_below_half

#print axioms Sudoku.Frontier.Offset.cutoff_iff
#print axioms Sudoku.Frontier.Offset.Exhaust.fast
#print axioms Sudoku.Frontier.Offset.Programs.Correct.run
#print axioms Sudoku.Frontier.Offset.solver_with_cutoff
#print axioms Sudoku.Frontier.Offset.solver
#print axioms Sudoku.Frontier.Offset.uniform_below_half

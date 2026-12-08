import Sudoku.RowClauseProgramBounds
import Sudoku.ExplicitCNFStream

/-!
# Binding native clause generation to the explicitly indexed SAT formula

The native producer is uniform in natural-number row data. Here its output is
identified with the arithmetic, literal-sorted CNF stream for finite incidence
rows, so that a canonical ordering program can consume its exact output wire.
-/

namespace Sudoku.RowClauseProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram SerializationWire

theorem transitionCodes_eq_sorted (x base : ℕ) :
    transitionCodes x base = ExplicitCNFSorted.transitionCodes x base := by
  simp [transitionCodes, ExplicitCNFSorted.transitionCodes, Nat.mul_add, Nat.add_assoc]

theorem emitTransitions_eq_sorted (base : ℕ) (xs : List ℕ) :
    emitTransitions base xs = ExplicitCNFSorted.emitTransitions base xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih => rw [emitTransitions, ExplicitCNFSorted.emitTransitions,
      transitionCodes_eq_sorted, ih]

theorem emitRow_eq_sorted (base : ℕ) (xs : List ℕ) :
    emitRow base xs = ExplicitCNFSorted.emitRow base xs := by
  rw [emitRow, ExplicitCNFSorted.emitRow, emitTransitions_eq_sorted]

theorem emitRows_eq_sorted (base : ℕ) (rows : List (List ℕ)) :
    emitRows base rows = ExplicitCNFSorted.emitRows base rows := by
  induction rows generalizing base with
  | nil => rfl
  | cons xs rows ih => rw [emitRows, ExplicitCNFSorted.emitRows, emitRow_eq_sorted, ih]

variable {n m : ℕ}

/-- Concrete natural-number input records in requirement order. -/
def rowNumbers (rows : Fin n → List (Fin m)) : List (List ℕ) :=
  List.ofFn (fun u => (rows u).map Fin.val)

theorem finalBase_rowNumbers (rows : Fin n → List (Fin m)) :
    finalBase m (rowNumbers rows) = ExplicitCNFIndices.variableCount rows := by
  rw [finalBase_eq, span_eq, ExplicitCNFIndices.variableCount_eq]
  simp only [rowNumbers, literalCount, List.map_ofFn, List.length_map,
    List.sum_ofFn, List.length_ofFn, ExplicitCNFIndices.incidenceCount, Function.comp_def]
  omega

theorem emitRows_rowNumbers (rows : Fin n → List (Fin m)) :
    emitRows m (rowNumbers rows) = ExplicitCNFSorted.sortedCodes rows := by
  rw [emitRows_eq_sorted]
  exact ExplicitCNFStream.emitRows_eq_sortedCodes rows

/-- Exact clean-boundary native production of the sorted literal-code wire. -/
theorem command_eval_explicit (rows : Fin n → List (Fin m)) :
    StructuredCalls.Eval command (instructionCost m (rowNumbers rows))
      (StructuredProgram.ioState (0 : Fin 8) (rawCNF m (rowNumbers rows)))
      (StructuredProgram.ioState (1 : Fin 8)
        (rawCNF (ExplicitCNFIndices.variableCount rows) (ExplicitCNFSorted.sortedCodes rows))) := by
  simpa only [finalBase_rowNumbers, emitRows_rowNumbers] using command_eval m (rowNumbers rows)

theorem runsIn_explicit (rows : Fin n → List (Fin m)) :
    RunsIn program (1000 * ((rawCNF m (rowNumbers rows)).length + 1) ^ 2)
      (initial program (rawCNF m (rowNumbers rows)))
      (terminal program
        (rawCNF (ExplicitCNFIndices.variableCount rows) (ExplicitCNFSorted.sortedCodes rows))) := by
  simpa only [finalBase_rowNumbers, emitRows_rowNumbers] using runsIn m (rowNumbers rows)

theorem primitive_runsIn_explicit (rows : Fin n → List (Fin m)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (primitiveOverhead program *
        (1000 * ((rawCNF m (rowNumbers rows)).length + 1) ^ 2))
      (primitiveCfg program (initial program (rawCNF m (rowNumbers rows))))
      (primitiveCfg program (terminal program
        (rawCNF (ExplicitCNFIndices.variableCount rows) (ExplicitCNFSorted.sortedCodes rows)))) := by
  simpa only [finalBase_rowNumbers, emitRows_rowNumbers] using
    primitive_runsIn m (rowNumbers rows)

end Sudoku.RowClauseProgram

import Sudoku.RowClauseProgram

/-!
# A uniform polynomial bound for the native row-to-CNF producer

The bound counts the execution proved in `RowClauseProgram`, including all
parsing, copied counters, clause emission, reversal, and header construction.
It holds for every finite list of natural-number rows, without an uncharged
oracle or a premise asserting the producer's running time.
-/

namespace Sudoku.RowClauseProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram SerializationWire

/-- The number of allocated private counter variables. -/
def span : List (List ℕ) → ℕ
  | [] => 0
  | xs :: rows => xs.length + 1 + span rows

theorem span_eq (rows : List (List ℕ)) :
    span rows = literalCount rows + rows.length := by
  induction rows with
  | nil => rfl
  | cons xs rows ih => simp only [span, literalCount_cons, List.length_cons, ih]; omega

theorem finalBase_eq (base : ℕ) (rows : List (List ℕ)) :
    finalBase base rows = base + span rows := by
  induction rows generalizing base with
  | nil => simp [finalBase, span]
  | cons xs rows ih => simp only [finalBase, span, ih]; omega

theorem transitionLoopCost_le (base : ℕ) (xs : List ℕ) :
    transitionLoopCost base xs ≤
      48 * (base + xs.length) * xs.length + 29 * xs.sum + 163 * xs.length + 1 := by
  induction xs generalizing base with
  | nil => simp [transitionLoopCost]
  | cons x xs ih =>
    have hi := ih (base + 1)
    simp only [transitionLoopCost, List.length_cons, List.sum_cons]
    nlinarith

theorem rowCost_le (base M : ℕ) (xs : List ℕ) (hb : base + xs.length ≤ M) :
    rowCost base xs ≤ 300 * (M + 1) * (xs.length + 1) + 35 * xs.sum := by
  have ht := transitionLoopCost_le base xs
  have hp := Nat.mul_le_mul_right xs.length hb
  dsimp only [rowCost]
  nlinarith [Nat.zero_le (M * xs.length)]

theorem rowLoopCost_le (base M : ℕ) (rows : List (List ℕ))
    (hb : base + span rows ≤ M) :
    rowLoopCost base rows ≤ 302 * (M + 1) * span rows + 35 * codeSum rows + 1 := by
  induction rows generalizing base with
  | nil => simp [rowLoopCost, span]
  | cons xs rows ih =>
    have hrow : base + xs.length ≤ M := by simp only [span] at hb; omega
    have hrest : base + xs.length + 1 + span rows ≤ M := by
      simpa only [span, Nat.add_assoc] using hb
    have hr := rowCost_le base M xs hrow
    have ht := ih (base + xs.length + 1) hrest
    simp only [rowLoopCost, span, codeSum_cons]
    nlinarith [Nat.zero_le (M * xs.length)]

@[simp] theorem fragment_append (as bs : List (List ℕ)) :
    fragment (as ++ bs) = fragment as ++ fragment bs := by
  simp [fragment, CounterClauseEmitProgram.fragment]

theorem fragment_transition_length (x base : ℕ) :
    (fragment (transitionCodes x base)).length = 12 * base + 6 * x + 36 := by
  simp [fragment, CounterClauseEmitProgram.fragment, CounterClauseEmitProgram.clauseRecord,
    transitionCodes, length_rawClause]
  omega

theorem fragment_units_length (base r : ℕ) :
    (fragment [[2 * base], [2 * (base + r) + 1]]).length = 4 * base + 2 * r + 9 := by
  simp [fragment, CounterClauseEmitProgram.fragment, CounterClauseEmitProgram.clauseRecord,
    length_rawClause]
  omega

theorem fragment_transitions_length_le (base : ℕ) (xs : List ℕ) :
    (fragment (emitTransitions base xs)).length ≤
      12 * (base + xs.length) * xs.length + 6 * xs.sum + 36 * xs.length := by
  induction xs generalizing base with
  | nil => simp [emitTransitions, fragment, CounterClauseEmitProgram.fragment]
  | cons x xs ih =>
    have hi := ih (base + 1)
    simp only [emitTransitions, fragment_append, List.length_append,
      fragment_transition_length, List.length_cons, List.sum_cons]
    nlinarith

theorem fragment_row_length_le (base M : ℕ) (xs : List ℕ)
    (hb : base + xs.length ≤ M) :
    (fragment (emitRow base xs)).length ≤
      60 * (M + 1) * (xs.length + 1) + 6 * xs.sum := by
  have ht := fragment_transitions_length_le base xs
  have hp := Nat.mul_le_mul_right xs.length hb
  simp only [emitRow, fragment_append, List.length_append, fragment_units_length]
  nlinarith [Nat.zero_le (M * xs.length)]

theorem fragment_rows_length_le (base M : ℕ) (rows : List (List ℕ))
    (hb : base + span rows ≤ M) :
    (fragment (emitRows base rows)).length ≤
      60 * (M + 1) * span rows + 6 * codeSum rows := by
  induction rows generalizing base with
  | nil => simp [emitRows, fragment, CounterClauseEmitProgram.fragment, span]
  | cons xs rows ih =>
    have hrow : base + xs.length ≤ M := by simp only [span] at hb; omega
    have hrest : base + xs.length + 1 + span rows ≤ M := by
      simpa only [span, Nat.add_assoc] using hb
    have hr := fragment_row_length_le base M xs hrow
    have ht := ih (base + xs.length + 1) hrest
    simp only [emitRows, fragment_append, List.length_append, span, codeSum_cons]
    nlinarith

def inputMeasure (m : ℕ) (rows : List (List ℕ)) : ℕ :=
  m + span rows + codeSum rows

theorem inputMeasure_le_length (m : ℕ) (rows : List (List ℕ)) :
    inputMeasure m rows ≤ (rawCNF m rows).length := by
  rw [length_rawCNF, inputMeasure, span_eq]
  omega

theorem instructionCost_bound_measure (m : ℕ) (rows : List (List ℕ)) :
    instructionCost m rows + 1 ≤ 1000 * (inputMeasure m rows + 1) ^ 2 := by
  let M := inputMeasure m rows
  have hb : m + span rows ≤ M := by dsimp [M, inputMeasure]; omega
  have hm : m ≤ M := by omega
  have hs : span rows ≤ M := by omega
  have hv : codeSum rows ≤ M := by dsimp [M, inputMeasure]; omega
  have hc := rowLoopCost_le m M rows hb
  have hf := fragment_rows_length_le m M rows hb
  have hV : finalBase m rows ≤ M := by rw [finalBase_eq]; exact hb
  have hp := Nat.mul_le_mul_left (M + 1) hs
  have hl : (rawList (rawList Encoding.encodeNat) (emitRows m rows)).length =
      (fragment (emitRows m rows)).length + 1 := by
    rw [CounterClauseEmitProgram.rawList_eq_fragment]
    simp
  change instructionCost m rows + 1 ≤ 1000 * (M + 1) ^ 2
  dsimp only [instructionCost]
  rw [hl]
  nlinarith

/-- Uniform quadratic source-instruction bound in the actual encoded input
length, including the final halt of the compiled program. -/
theorem instructionCost_bound (m : ℕ) (rows : List (List ℕ)) :
    instructionCost m rows + 1 ≤ 1000 * ((rawCNF m rows).length + 1) ^ 2 := by
  refine (instructionCost_bound_measure m rows).trans ?_
  gcongr
  exact inputMeasure_le_length m rows

theorem runsIn (m : ℕ) (rows : List (List ℕ)) :
    RunsIn program (1000 * ((rawCNF m rows).length + 1) ^ 2)
      (initial program (rawCNF m rows))
      (terminal program (rawCNF (finalBase m rows) (emitRows m rows))) :=
  ⟨instructionCost m rows + 1, instructionCost_bound m rows, trace m rows⟩

/-- The primitive-machine factor is a constant of the single fixed producer. -/
theorem primitive_runsIn (m : ℕ) (rows : List (List ℕ)) :
    Computation.RunsIn (BitProgram.primitive program).step
      (primitiveOverhead program * (1000 * ((rawCNF m rows).length + 1) ^ 2))
      (primitiveCfg program (initial program (rawCNF m rows)))
      (primitiveCfg program
        (terminal program (rawCNF (finalBase m rows) (emitRows m rows)))) :=
  (primitive m rows).mono (Nat.mul_le_mul_left _ (instructionCost_bound m rows))

end Sudoku.RowClauseProgram

import Sudoku.GreedyRoundProgram
import Sudoku.GreedyRoundRepresentations
import Sudoku.GreedyActiveIndexSemantics

/-!
Actual executions of the concrete subprogram calls in the fixed round frame.
The inputs are explicitly embedded source configurations. These are reusable
linking lemmas; the copying and state-matching proof between successive phases
is still required to establish a complete round execution.
-/

namespace Sudoku.GreedyRoundProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def indexInput (bits : List Bool) : State 4 4 :=
  ⟨fun _ => false, GreedyIndexRecordsProgram.stackWords bits [] [] []⟩

theorem indexInput_initial (bits : List Bool) :
    initial GreedyIndexRecordsProgram.program bits =
      (indexInput bits).withPC (some GreedyIndexRecordsProgram.program.entry) := by
  apply congrArg (fun words : Fin 4 → List Bool =>
    (⟨some GreedyIndexRecordsProgram.program.entry, fun _ => false, words⟩ : Cfg 4 4 23))
  funext i
  fin_cases i <;> rfl

def indexOutput (bits : List Bool) : State 4 4 :=
  ⟨GreedyIndexRecordsProgram.regs false false,
    GreedyIndexRecordsProgram.stackWords
      (ProgramEncoding.encodeRecords (GreedyIndexRecordsProgram.records 0 bits))
      (GreedyIndexRecordsProgram.unary bits.length) [] []⟩

/-- The listed vertices come from the real mask scan in increasing order. -/
theorem indicesCall_eval {m : ℕ} (s : Finset (Fin m)) (frame : Data) :
    ∃ n ≤ 100 * (m + 1)^2,
      Eval indicesCall n
        (embedState (registers (by decide)) indicesStacks frame
          (indexInput (GreedyActiveIndexSemantics.mask s)))
        (embedState (registers (by decide)) indicesStacks frame
          (indexOutput (GreedyActiveIndexSemantics.mask s))) := by
  obtain ⟨n, hn, ht⟩ := GreedyActiveIndexSemantics.program_candidates_runs s
  rw [indexInput_initial] at ht
  exact ⟨n, hn, eval_call_lifted GreedyIndexRecordsProgram.program
    (registers (by decide)) indicesStacks frame (registers_injective _) indicesStacks_injective
    (a := indexInput (GreedyActiveIndexSemantics.mask s))
    (b := indexOutput (GreedyActiveIndexSemantics.mask s)) ht⟩

theorem indicesCall_output {m : ℕ} (s : Finset (Fin m)) (frame : Data) :
    (embedState (registers (by decide)) indicesStacks frame
      (indexOutput (GreedyActiveIndexSemantics.mask s))).stacks Port.vertices =
        GreedySelectVertexProgram.vertexWire (GreedyActiveIndexSemantics.candidates s) := by
  have h := embedState_stack (registers (by decide)) indicesStacks frame
    (indexOutput (GreedyActiveIndexSemantics.mask s)) indicesStacks_injective 0
  simpa [indexOutput, indicesStacks, GreedyIndexRecordsProgram.stackWords,
    GreedyActiveIndexSemantics.records_eq_candidates, GreedySelectVertexProgram.vertexWire,
    GreedySelectVertexProgram.vertexRecords, GreedyIndexRecordsProgram.unary,
    Subexp.UnaryCompare.encode] using h

def countInput (bits : List Bool) : State 2 2 := ⟨![false, false], ![bits, []]⟩
def countOutput (k : ℕ) : State 2 2 := ⟨![false, false], ![[], List.replicate k true]⟩

/-- Popcount is the actual five-label program, now connected to the finite
active-set cardinality used by the threshold test. -/
theorem countCall_eval {m : ℕ} (s : Finset (Fin m)) (frame : Data) :
    Eval countCall (3 * m + s.card + 3)
      (embedState (registers (by decide)) countStacks frame
        (countInput (GreedyActiveIndexSemantics.mask s)))
      (embedState (registers (by decide)) countStacks frame (countOutput s.card)) := by
  have ht := GreedyDegreeProgram.halt_trace (GreedyActiveIndexSemantics.mask s)
  rw [GreedyDegreeProgram.initial_eq] at ht
  simp only [GreedyDegreeProgram.final, GreedyActiveIndexSemantics.mask_length,
    GreedyActiveIndexSemantics.mask_count_true] at ht
  exact eval_call_lifted GreedyDegreeProgram.program (registers (by decide)) countStacks frame
    (registers_injective _) countStacks_injective
    (a := countInput (GreedyActiveIndexSemantics.mask s)) (b := countOutput s.card) ht

theorem thresholdCall_eval (active threshold : List Bool) (regs : Fin 4 → Bool)
    (frame : Data) :
    ∃ n ≤ 4 * min active.length threshold.length + 8, ∃ e : State 4 2,
      Eval thresholdCall n
        (embedState (registers (by decide)) thresholdStacks frame
          (GreedyControllerProgram.Threshold.input regs active threshold))
        (embedState (registers (by decide)) thresholdStacks frame e) ∧
      (embedState (registers (by decide)) thresholdStacks frame e).regs 3 =
        decide (threshold.length < active.length) := by
  obtain ⟨n, hn, e, ht, hout⟩ :=
    GreedyControllerProgram.Threshold.threshold_trace regs active threshold
  refine ⟨n, hn, e, eval_call_lifted _ _ _ _ (registers_injective _)
    thresholdStacks_injective ht, ?_⟩
  exact (embedState_register (registers (by decide)) thresholdStacks frame e
    (registers_injective _) 3).trans hout

/-- The callback/parser execution is linked into its actual global ports.
The reversed order of selected rows is retained explicitly in its output. -/
theorem filterCall_eval (a r : List Bool) (hr : r.length = a.length)
    (records : List (List Bool)) (regs : Fin 8 → Bool) (frame : Data)
    (valid : ∀ bits ∈ records, bits.length = a.length) :
    ∃ n ≤ 4 + records.length * (42 * a.length + 40), ∃ e : State 8 10,
      Eval filterCall n
        (embedState (registers (by decide)) filterStacks frame
          (RecordPrograms.state GreedyCandidateFilterProgram.ports
            (GreedyMaskCallbackProgram.state regs a r [] [] [false])
            false true false (Encoding.encodeList id records) []))
        (embedState (registers (by decide)) filterStacks frame e) ∧
      (embedState (registers (by decide)) filterStacks frame e).stacks Port.pool =
        Encoding.encodeList id ((records.filter (GreedyCandidateFilterProgram.keep a r)).reverse) := by
  obtain ⟨n, next, hn, hi, hout, he⟩ :=
    GreedyCandidateFilterProgram.filter_eval a r hr records [] [] regs valid
  simp only [List.append_nil] at hout he
  let e := RecordPrograms.state GreedyCandidateFilterProgram.ports next false true false [] []
  have ht := compiled_halt_trace he 7 8
  refine ⟨n + 1, by omega, e, eval_call_lifted _ _ _ _ (registers_injective _)
    filterStacks_injective ht, ?_⟩
  have h := embedState_stack (registers (by decide)) filterStacks frame e filterStacks_injective 8
  exact h.trans (by simpa [e, RecordPrograms.state, GreedyCandidateFilterProgram.ports] using hout)

/-- Every degree comes from scanning the concrete filtered incidence table. -/
theorem degreeCall_eval {m : ℕ} (rows : List (Finset (Fin m))) (hn : rows.Nodup)
    (vertices : List (Fin m)) (frame : Data) :
    ∃ n ≤ 23 + vertices.length * (rows.length * (35 * m + 61) + 8 * m + 53),
      Eval degreeCall n
        (embedState (registers (by decide)) degreeStacks frame
          (GreedyDegreeTableProgram.data false false false false false false [] [] []
            (familyWire rows) (GreedySelectVertexProgram.vertexWire vertices) []))
        (embedState (registers (by decide)) degreeStacks frame
          (GreedyDegreeTableProgram.data false false false false true false [] [] []
            (familyWire rows) [] (GreedyContainerProgram.preparedInput rows.toFinset vertices))) := by
  obtain ⟨n, hbound, ht⟩ := GreedyDegreeTableProgram.program_degrees_runs rows hn vertices []
  simp only [List.append_nil] at ht
  exact ⟨n, hbound, eval_call_lifted _ _ _ _ (registers_injective _) degreeStacks_injective ht⟩

theorem selectCall_eval {m : ℕ} (pool : Finset (Finset (Fin m)))
    (a : Fin m) (tail : List (Fin m)) (hsorted : (a :: tail).Pairwise (· ≤ ·)) (frame : Data) :
    ∃ n ≤ GreedySelectVertexProgram.bitBudget
        (GreedyContainerProgram.preparedInput pool (a :: tail))
        (GreedySelectVertexProgram.vertexWire (a :: tail)),
      ∃ e : GreedySelectVertexProgram.Data,
      Eval selectCall n
        (embedState (registers (by decide)) selectStacks frame
          (GreedySelectVertexProgram.minimumState (Subexp.MinimumProgram.inputState
            (GreedyContainerProgram.degreeRecords pool (a :: tail)))
            (GreedySelectVertexProgram.vertexWire (a :: tail))))
        (embedState (registers (by decide)) selectStacks frame e) ∧
      (embedState (registers (by decide)) selectStacks frame e).stacks Port.query =
        Subexp.UnaryCompare.encode
          (GreedyContainers.query (a :: tail).toFinset pool (by simp)).val := by
  obtain ⟨n, hn, e, ht, hout⟩ := GreedySelectVertexProgram.select_query_trace pool a tail hsorted
  refine ⟨n, hn, e, eval_call_lifted _ _ _ _ (registers_injective _) selectStacks_injective ht, ?_⟩
  exact (embedState_stack (registers (by decide)) selectStacks frame e selectStacks_injective 9).trans hout

/-- The selected identifier drives an actual in-place update of the two
persistent masks, while the target and identifier words are restored. -/
theorem updateCall_eval {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (q : List Bool) (hq : q.length = v.val)
    (regs : Fin 5 → Bool) (frame : Data) :
    let next := if v ∈ target then GreedyContainers.accept st v else GreedyContainers.reject st v
    ∃ e : Fin 5 → Bool,
      Eval updateCall (21 * v.val + 20)
        (embedState (registers (by decide)) updateStacks frame
          ⟨regs, ![q, GreedyQueryUpdateSemantics.mask st.accepted,
            GreedyQueryUpdateSemantics.mask st.rejected, GreedyQueryUpdateSemantics.mask target,
            [], [], [], []]⟩)
        (embedState (registers (by decide)) updateStacks frame
          ⟨e, ![q, GreedyQueryUpdateSemantics.mask next.accepted,
            GreedyQueryUpdateSemantics.mask next.rejected, GreedyQueryUpdateSemantics.mask target,
            [], [], [], []]⟩) := by
  dsimp only
  obtain ⟨e, he⟩ := GreedyQueryUpdateProgram.update_state_eval st target v q hq regs
  cases he with
  | call p ht =>
    exact ⟨e, eval_call_lifted _ _ _ _ (registers_injective _) updateStacks_injective ht⟩

end Sudoku.GreedyRoundProgram

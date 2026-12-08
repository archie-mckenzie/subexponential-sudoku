import Sudoku.GreedyMaskCallbackProgram
import Sudoku.GreedyContainers

/-!
# A measured finite program filtering the greedy candidate family

The record parser, preserving mask copies, Boolean predicate, and conditional
record writer all execute fixed finite instruction tables. The resulting
family is the reverse of the compatible input rows. The order reversal is
explicit, and does not affect the represented candidate set.
-/

namespace Sudoku.GreedyCandidateFilterProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls


def ports : RecordPrograms.Ports 8 10 where
  tag := 0
  present := 3
  found := 7
  source := 7
  payload := 6
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (a r : List Bool) (base : State 8 10) : Prop :=
  ∃ regs payload source output, base = GreedyMaskCallbackProgram.state regs a r payload source output

def keep (a r bits : List Bool) : Bool := GreedyMaskFiltersProgram.compatible a bits.reverse r

def cost (bits : List Bool) : ℕ := 36 * bits.length + 33

abbrev command : Cmd 8 10 := RecordPrograms.iterate ports GreedyMaskCallbackProgram.callback

def program := StructuredCalls.compiled command 7 8

theorem iterator_state (regs : Fin 8 → Bool) (a r payload source output : List Bool)
    (v pr f : Bool) (source' payload' : List Bool) :
    RecordPrograms.state ports (GreedyMaskCallbackProgram.state regs a r payload source output)
      v pr f source' payload' =
    GreedyMaskCallbackProgram.state (Function.update (Function.update (Function.update regs 0 v) 3 pr) 7 f)
      a r payload' source' output := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [RecordPrograms.state, ports, GreedyMaskCallbackProgram.state, GreedyMaskCallbackProgram.scratchState]

theorem callback_contract (a r : List Bool) (hr : r.length = a.length) :
    RecordPrograms.CallbackContractWithOn ports GreedyMaskCallbackProgram.callback (fun _ => false)
      cost (invariant a r) (SubexpNormalizeProgram.FilterEffect 8 (keep a r))
      (fun bits => bits.length = a.length) := by
  rintro bits tail base hb ⟨regs, payload, source, output, rfl⟩
  let startRegs := Function.update (Function.update (Function.update regs 0 false) 3 true) 7 false
  obtain ⟨n, nextRegs, hn, h0, h3, h7, he⟩ :=
    GreedyMaskCallbackProgram.callback_eval startRegs a r bits tail output hb hr
  let result := if keep a r bits then true :: (Encoding.frame bits ++ output) else output
  let next := GreedyMaskCallbackProgram.state nextRegs a r [] tail result
  refine ⟨n, next, ?_, ⟨nextRegs, [], tail, result, rfl⟩, ?_, ?_⟩
  · simpa [cost, hb] using hn
  · rfl
  · dsimp only [next]
    rw [iterator_state, iterator_state]
    have hreset :
        Function.update (Function.update (Function.update nextRegs 0 false) 3 true) 7 false =
        nextRegs := by
      funext i
      fin_cases i <;> simp [h0, h3, h7]
    rw [hreset]
    change Eval GreedyMaskCallbackProgram.callback n
      (GreedyMaskCallbackProgram.state startRegs a r bits.reverse tail output)
      (GreedyMaskCallbackProgram.state nextRegs a r [] tail
        (if GreedyMaskCallbackProgram.compatible a bits.reverse r then
          true :: (Encoding.frame bits ++ output) else output))
    exact he

theorem unread_false (records : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) records suffix = suffix := by
  induction records <;> simp_all [RecordPrograms.unread]

theorem any_false (records : List (List Bool)) : records.any (fun _ => false) = false := by
  induction records <;> simp_all

theorem budget_eq (a : List Bool) (records : List (List Bool))
    (valid : ∀ bits ∈ records, bits.length = a.length) :
    RecordPrograms.budget cost records = records.length * (42 * a.length + 40) := by
  induction records with
  | nil => simp [RecordPrograms.budget]
  | cons bits rest ih =>
    have hb := valid bits (by simp)
    have ht := ih (fun bits hi => valid bits (by simp [hi]))
    simp [RecordPrograms.budget, cost, hb, ht, Nat.add_mul]
    omega

/-- Every input bit, delimiter, copy, and Boolean comparison is charged.
There is no callback or machine-execution hypothesis in this theorem. -/
theorem filter_eval (a r : List Bool) (hr : r.length = a.length)
    (records acc : List (List Bool)) (suffix : List Bool) (regs : Fin 8 → Bool)
    (valid : ∀ bits ∈ records, bits.length = a.length) :
    ∃ (n : ℕ) (next : State 8 10),
      n ≤ 3 + records.length * (42 * a.length + 40) ∧ invariant a r next ∧
      next.stacks 8 = Encoding.encodeList id ((records.filter (keep a r)).reverse ++ acc) ∧
      Eval command n
        (RecordPrograms.state ports
          (GreedyMaskCallbackProgram.state regs a r [] [] (Encoding.encodeList id acc))
          false true false (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  let base := GreedyMaskCallbackProgram.state regs a r [] [] (Encoding.encodeList id acc)
  have hbase : invariant a r base := ⟨regs, [], [], _, rfl⟩
  obtain ⟨n, next, hn, hnext, history, he⟩ :=
    RecordPrograms.iterate_run_with_on ports GreedyMaskCallbackProgram.callback (fun _ => false)
      cost (invariant a r) (SubexpNormalizeProgram.FilterEffect 8 (keep a r))
      (fun bits => bits.length = a.length) (callback_contract a r hr)
      records suffix base valid hbase false true false
  have hout := SubexpNormalizeProgram.filterVisits_result 8 (keep a r) history acc (by rfl)
  refine ⟨n, next, ?_, hnext, hout, ?_⟩
  · simpa [budget_eq a records valid] using hn
  · simpa [command, base, unread_false, any_false] using he

/-- A driver-facing boundary with arbitrary initial registers. The parser
initializes its own flags; no uncharged register-reset step is required. -/
theorem filter_run (a r : List Bool) (hr : r.length = a.length)
    (records acc : List (List Bool)) (suffix : List Bool) (regs : Fin 8 → Bool)
    (valid : ∀ bits ∈ records, bits.length = a.length) :
    ∃ (n : ℕ) (rf : Fin 8 → Bool),
      n ≤ 3 + records.length * (42 * a.length + 40) ∧
      rf 0 = false ∧ rf 3 = true ∧ rf 7 = false ∧
      Eval command n
        (GreedyMaskCallbackProgram.state regs a r []
          (Encoding.encodeList id records ++ suffix) (Encoding.encodeList id acc))
        (GreedyMaskCallbackProgram.state rf a r [] suffix
          (Encoding.encodeList id ((records.filter (keep a r)).reverse ++ acc))) := by
  let base := GreedyMaskCallbackProgram.state regs a r [] [] (Encoding.encodeList id acc)
  have hbase : invariant a r base := ⟨regs, [], [], _, rfl⟩
  obtain ⟨n, next, hn, hnext, history, he⟩ :=
    RecordPrograms.iterate_run_with_on ports GreedyMaskCallbackProgram.callback (fun _ => false)
      cost (invariant a r) (SubexpNormalizeProgram.FilterEffect 8 (keep a r))
      (fun bits => bits.length = a.length) (callback_contract a r hr)
      records suffix base valid hbase (regs 0) (regs 3) (regs 7)
  have hout := SubexpNormalizeProgram.filterVisits_result 8 (keep a r) history acc (by rfl)
  obtain ⟨nextRegs, payload, source, output, rfl⟩ := hnext
  change output = Encoding.encodeList id ((records.filter (keep a r)).reverse ++ acc) at hout
  subst output
  let rf := Function.update (Function.update (Function.update nextRegs 0 false) 3 true) 7 false
  refine ⟨n, rf, ?_, by simp [rf], by simp [rf], by simp [rf], ?_⟩
  · simpa [budget_eq a records valid] using hn
  · have hregs : Function.update (Function.update (Function.update regs 0 (regs 0))
        3 (regs 3)) 7 (regs 7) = regs := by simp
    simpa [command, base, iterator_state, unread_false, any_false, rf, hregs] using he

/-- A primitive-machine execution of the complete family filter, including
its final halt, with a uniform linear bound in family size and mask width. -/
theorem filter_primitive (a r : List Bool) (hr : r.length = a.length)
    (records acc : List (List Bool)) (suffix : List Bool) (regs : Fin 8 → Bool)
    (valid : ∀ bits ∈ records, bits.length = a.length) :
    ∃ (n : ℕ) (next : State 8 10),
      n ≤ 4 + records.length * (42 * a.length + 40) ∧ invariant a r next ∧
      next.stacks 8 = Encoding.encodeList id ((records.filter (keep a r)).reverse ++ acc) ∧
      Computation.RunsIn (primitive program).step (primitiveOverhead program * n)
        (primitiveCfg program
          ((RecordPrograms.state ports
            (GreedyMaskCallbackProgram.state regs a r [] [] (Encoding.encodeList id acc))
            false true false (Encoding.encodeList id records ++ suffix) []).withPC
              (some program.entry)))
        (primitiveCfg program
          ((RecordPrograms.state ports next false true false suffix []).withPC none)) := by
  obtain ⟨n, next, hn, hnext, hout, he⟩ := filter_eval a r hr records acc suffix regs valid
  exact ⟨n + 1, next, by omega, hnext, hout, StructuredCalls.primitive_execution he 7 8⟩

def rowCode {m : ℕ} (row : Finset (Fin m)) : List Bool := (GreedyMaskFiltersProgram.mask row).reverse

def rowsCode {m : ℕ} (rows : List (Finset (Fin m))) : List (List Bool) := rows.map rowCode

def selectedRows {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) : List (Finset (Fin m)) :=
  rows.filter (fun row => decide (accepted ⊆ row ∧ Disjoint row rejected))

@[simp] theorem rowCode_length {m : ℕ} (row : Finset (Fin m)) :
    (rowCode row).length = m := by simp [rowCode, GreedyMaskFiltersProgram.mask]

theorem rowCode_injective {m : ℕ} : Function.Injective (rowCode (m := m)) := by
  intro a b h
  have hm := List.reverse_injective h
  have hf := List.ofFn_injective hm
  ext i
  have hi := congrFun hf i
  simpa only [decide_eq_decide] using hi

theorem keep_rowCode {m : ℕ} (accepted row rejected : Finset (Fin m)) :
    keep (GreedyMaskFiltersProgram.mask accepted) (GreedyMaskFiltersProgram.mask rejected) (rowCode row) =
      decide (accepted ⊆ row ∧ Disjoint row rejected) := by
  apply Bool.eq_iff_iff.mpr
  simp [keep, rowCode, GreedyMaskFiltersProgram.compatible_mask_iff]

theorem filter_rowsCode {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) :
    (rowsCode rows).filter (keep (GreedyMaskFiltersProgram.mask accepted) (GreedyMaskFiltersProgram.mask rejected)) =
      rowsCode (selectedRows accepted rejected rows) := by
  unfold rowsCode selectedRows
  rw [List.filter_map]
  congr 1
  congr 1
  funext row
  exact keep_rowCode accepted row rejected

theorem selectedRows_candidates {m : ℕ} (family : Finset (Finset (Fin m)))
    (ell : ℕ) (st : GreedyContainers.State (Fin m))
    (rows : List (Finset (Fin m)))
    (hrows : rows.toFinset = GreedyContainers.small family ell) :
    (selectedRows st.accepted st.rejected rows).toFinset =
      GreedyContainers.candidates family ell st := by
  ext row
  simp [selectedRows, GreedyContainers.candidates, ← hrows]

theorem selectedRows_length_le {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) :
    (selectedRows accepted rejected rows).length ≤ rows.length :=
  List.length_filter_le _ _

theorem selectedRows_nodup {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) (h : rows.Nodup) :
    (selectedRows accepted rejected rows).Nodup := h.filter _

theorem output_records_nodup {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) (h : rows.Nodup) :
    (rowsCode (selectedRows accepted rejected rows)).reverse.Nodup := by
  exact List.nodup_reverse.mpr
    ((selectedRows_nodup accepted rejected rows h).map rowCode_injective)

theorem output_records_width {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) :
    ∀ bits ∈ (rowsCode (selectedRows accepted rejected rows)).reverse, bits.length = m := by
  intro bits hb
  have hb' : bits ∈ rowsCode (selectedRows accepted rejected rows) := by simpa using hb
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp hb'
  exact rowCode_length row

theorem rowsCode_length {m : ℕ} (rows : List (Finset (Fin m))) :
    (rowsCode rows).length = rows.length := by simp [rowsCode]

theorem serialized_rows_length {m : ℕ} (rows : List (Finset (Fin m))) :
    (Encoding.encodeList id (rowsCode rows)).length = rows.length * (2 * m + 2) + 1 := by
  induction rows with
  | nil => simp [rowsCode, Encoding.encodeList]
  | cons row rest ih =>
    change (Encoding.encodeList id (rowCode row :: rowsCode rest)).length = _
    simp only [Encoding.length_encodeList_cons, id_eq, rowCode_length, ih, List.length_cons]
    ring

/-- Specialized execution on the finite-set masks used by the Sudoku
reduction. The same fixed machine and overhead work for every width and
every family size. Preparing the input tape is the caller's obligation. -/
theorem candidates_execution {m : ℕ} (accepted rejected : Finset (Fin m))
    (rows : List (Finset (Fin m))) (regs : Fin 8 → Bool) :
    ∃ (n : ℕ) (next : State 8 10),
      n ≤ 4 + rows.length * (42 * m + 40) ∧
      invariant (GreedyMaskFiltersProgram.mask accepted) (GreedyMaskFiltersProgram.mask rejected) next ∧
      next.stacks 8 = Encoding.encodeList id
        (rowsCode (selectedRows accepted rejected rows)).reverse ∧
      Computation.RunsIn (primitive program).step (primitiveOverhead program * n)
        (primitiveCfg program
          ((RecordPrograms.state ports
            (GreedyMaskCallbackProgram.state regs (GreedyMaskFiltersProgram.mask accepted)
              (GreedyMaskFiltersProgram.mask rejected) [] [] (Encoding.encodeList id []))
            false true false (Encoding.encodeList id (rowsCode rows)) []).withPC
              (some program.entry)))
        (primitiveCfg program
          ((RecordPrograms.state ports next false true false [] []).withPC none)) := by
  have hr : (GreedyMaskFiltersProgram.mask rejected).length =
      (GreedyMaskFiltersProgram.mask accepted).length := by simp [GreedyMaskFiltersProgram.mask]
  have valid : ∀ bits ∈ rowsCode rows,
      bits.length = (GreedyMaskFiltersProgram.mask accepted).length := by
    intro bits hb
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hb
    simp [GreedyMaskFiltersProgram.mask]
  obtain ⟨n, next, hn, hi, hout, hrun⟩ :=
    filter_primitive (GreedyMaskFiltersProgram.mask accepted)
      (GreedyMaskFiltersProgram.mask rejected) hr (rowsCode rows) [] [] regs valid
  refine ⟨n, next, ?_, hi, ?_, ?_⟩
  · simpa [rowsCode_length, GreedyMaskFiltersProgram.mask] using hn
  · simpa [filter_rowsCode] using hout
  · simpa using hrun

/-- A single machine constant suffices uniformly over all mask widths and
all canonical-family sizes. The bound comes from the execution above. -/
theorem primitive_budget_le (m count : ℕ) :
    primitiveOverhead program * (4 + count * (42 * m + 40)) ≤
      (82 * primitiveOverhead program) * (m + 1) * (count + 1) := by
  have h : 4 + count * (42 * m + 40) ≤ 82 * (m + 1) * (count + 1) := by
    nlinarith
  calc
    primitiveOverhead program * (4 + count * (42 * m + 40)) ≤
        primitiveOverhead program * (82 * (m + 1) * (count + 1)) :=
      Nat.mul_le_mul_left _ h
    _ = (82 * primitiveOverhead program) * (m + 1) * (count + 1) := by ring

theorem primitive_budget_le_serialized {m : ℕ} (rows : List (Finset (Fin m))) :
    primitiveOverhead program * (4 + rows.length * (42 * m + 40)) ≤
      (21 * primitiveOverhead program) *
        ((Encoding.encodeList id (rowsCode rows)).length + 1) := by
  rw [serialized_rows_length]
  have h : 4 + rows.length * (42 * m + 40) ≤
      21 * (rows.length * (2 * m + 2) + 1 + 1) := by nlinarith
  calc
    primitiveOverhead program * (4 + rows.length * (42 * m + 40)) ≤
        primitiveOverhead program * (21 * (rows.length * (2 * m + 2) + 1 + 1)) :=
      Nat.mul_le_mul_left _ h
    _ = (21 * primitiveOverhead program) *
        (rows.length * (2 * m + 2) + 1 + 1) := by ring

end Sudoku.GreedyCandidateFilterProgram

import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-!
A bounded-storage version of the existing framed-record iterator. The source
program is exactly `RecordPrograms.iterate`; only its callback specification
is strengthened. A callback may use a cost justified by the actual remaining
input plus accumulated output. Emitting at most one record of the consumed
width preserves that storage budget through every iteration.

This is a generic composition lemma. Its callback premise is an actual
`StructuredCalls.Eval` statement and must be discharged by the concrete
fingerprint program when this lemma is instantiated.
-/

namespace Sudoku.GreedyBoundedRecordLoop

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls RecordPrograms

/-- Exact space released by consuming one tagged, escaped payload. -/
def allowance (bits : List Bool) : ℕ := 2 * bits.length + 2

theorem encoded_cons_length (bits : List Bool) (rest : List (List Bool))
    (suffix : List Bool) :
    (Encoding.encodeList id (bits :: rest) ++ suffix).length =
      allowance bits + (Encoding.encodeList id rest ++ suffix).length := by
  simp only [List.length_append, Encoding.length_encodeList_cons, id_eq, allowance]
  omega

/-- A callback is required to execute only when its actual source/output
budget is available. Unlike an unrestricted callback contract, this does not
implicitly require every possible suffix to fit in the same live-bit bound. -/
abbrev Contract {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (validPayload : List Bool → Prop) (output : Fin s) (capacity : ℕ) : Prop :=
  ∀ (bits tail : List Bool) (base : State r s), validPayload bits → invariant base →
    tail.length + (base.stacks output).length + allowance bits ≤ capacity →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧
      effect bits base next ∧
      (next.stacks output).length ≤ (base.stacks output).length + allowance bits ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true (test bits) tail [])

/-- The existing loop executes with the same instruction count as before.
Its input/output storage budget is propagated by the actual consumed frame,
and therefore does not accumulate an extra multiplicative factor per row. -/
theorem loop_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (output : Fin s) (capacity : ℕ)
    (contract : Contract p callback test cost invariant effect validPayload output capacity)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (bounded : (Encoding.encodeList id records ++ suffix).length +
      (base.stacks output).length ≤ capacity) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      (unread test records suffix).length + (next.stacks output).length ≤ capacity ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_, ?_⟩
      · simp only [Encoding.encodeList, List.length_append, List.length_cons,
          List.length_nil] at bounded
        change suffix.length + (base.stacks output).length ≤ capacity
        omega
      · apply Eval.while_false
        simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      have hcapacity : tail.length + (base.stacks output).length + allowance bits ≤ capacity := by
        rw [encoded_cons_length] at bounded
        change allowance bits + tail.length + (base.stacks output).length ≤ capacity at bounded
        omega
      obtain ⟨n, middle, hn, hmiddle, heffect, hgrowth, hcallback⟩ :=
        contract bits tail base (validRecords bits (by simp)) valid hcapacity
      have hmiddleCapacity : tail.length + (middle.stacks output).length ≤ capacity := by
        omega
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_, ?_⟩
          · simp only [budget]
            omega
          · simpa only [unread, ht, ↓reduceIte] using hmiddleCapacity
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hfinalCapacity, hrest⟩ :=
            ih middle (fun item hi => validRecords item (by simp [hi])) hmiddle hmiddleCapacity
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_, ?_⟩
          · simp only [budget]
            omega
          · simpa only [unread, ht, Bool.false_eq_true, ↓reduceIte] using hfinalCapacity
          · simpa [loop, body, unread, ht] using hrun

/-- The physical initial flag writes, first input pop, and the same fixed
record loop compose to an actual measured execution. -/
theorem iterate_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (output : Fin s) (capacity : ℕ)
    (contract : Contract p callback test cost invariant effect validPayload output capacity)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (bounded : (Encoding.encodeList id records ++ suffix).length +
      (base.stacks output).length ≤ capacity) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      (unread test records suffix).length + (next.stacks output).length ≤ capacity ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hcapacity, hloop⟩ :=
    loop_run p callback test cost invariant effect validPayload output capacity contract
      records suffix base validRecords valid bounded
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, hcapacity, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

/-- The fixed compiled instruction table has only its final halt added to
the counted parser/callback execution. -/
theorem program_trace {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (output : Fin s) (capacity : ℕ)
    (contract : Contract p callback test cost invariant effect validPayload output capacity)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (bounded : (Encoding.encodeList id records ++ suffix).length +
      (base.stacks output).length ≤ capacity) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 4 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      (unread test records suffix).length + (next.stacks output).length ≤ capacity ∧
      Trace (compiled (iterate p callback) p.source output) n
        ((state p base v pr f (Encoding.encodeList id records ++ suffix) []).withPC
          (some (compiled (iterate p callback) p.source output).entry))
        ((state p next false true (records.any test) (unread test records suffix) []).withPC none) := by
  obtain ⟨n, next, hn, hnext, hhistory, hcapacity, he⟩ :=
    iterate_run p callback test cost invariant effect validPayload output capacity contract
      records suffix base validRecords valid bounded v pr f
  exact ⟨n + 1, next, by omega, hnext, hhistory, hcapacity,
    compiled_halt_trace he p.source output⟩

/-- A retained fingerprint emits exactly its one-record allowance when the
container has the same dense-mask width. Rejected fingerprints emit nothing. -/
theorem emit_growth (bits result output : List Bool) (hwidth : result.length ≤ bits.length) :
    (true :: (Encoding.frame result ++ output)).length ≤ output.length + allowance bits := by
  simp only [List.length_cons, List.length_append, Encoding.length_frame, allowance]
  omega

theorem unchanged_growth (bits output : List Bool) :
    output.length ≤ output.length + allowance bits := Nat.le_add_right _ _

theorem uniform_budget_le (cost width : ℕ) (records : List (List Bool))
    (hw : ∀ bits ∈ records, bits.length ≤ width) :
    budget (fun _ => cost) records ≤ records.length * (6 * width + cost + 7) := by
  induction records with
  | nil => simp [budget]
  | cons bits rest ih =>
      have hbits := hw bits (by simp)
      have hrest := ih (fun item hi => hw item (by simp [hi]))
      simp only [budget, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem unread_never (records : List (List Bool)) (suffix : List Bool) :
    unread (fun _ => false) records suffix = suffix := by
  induction records with
  | nil => rfl
  | cons bits rest ih => simpa only [unread, Bool.false_eq_true, ↓reduceIte] using ih

/-- The form used by the all-fingerprint pass: every row is visited, while
the callback itself decides whether that row contributes an output record. -/
theorem all_records_trace {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (cost width : ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (output : Fin s) (capacity : ℕ)
    (contract : Contract p callback (fun _ => false) (fun _ => cost)
      invariant effect validPayload output capacity)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (hw : ∀ bits ∈ records, bits.length ≤ width)
    (bounded : (Encoding.encodeList id records ++ suffix).length +
      (base.stacks output).length ≤ capacity) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 4 + records.length * (6 * width + cost + 7) ∧
      invariant next ∧ Visits (fun _ => false) effect records base next ∧
      suffix.length + (next.stacks output).length ≤ capacity ∧
      Trace (compiled (iterate p callback) p.source output) n
        ((state p base v pr f (Encoding.encodeList id records ++ suffix) []).withPC
          (some (compiled (iterate p callback) p.source output).entry))
        ((state p next false true false suffix []).withPC none) := by
  obtain ⟨n, next, hn, hnext, hhistory, hcapacity, he⟩ :=
    program_trace p callback (fun _ => false) (fun _ => cost) invariant effect
      validPayload output capacity contract records suffix base validRecords valid bounded v pr f
  have hb := uniform_budget_le cost width records hw
  rw [unread_never] at hcapacity he
  have hfalse : records.any (fun _ => false) = false := by simp
  rw [hfalse] at he
  exact ⟨n, next, by omega, hnext, hhistory, hcapacity, he⟩

/-- The initial capacity for a dense-mask list and an already paid output
terminator is linear in the number and width of the materialized records. -/
theorem initial_capacity (width : ℕ) (records : List (List Bool))
    (hw : ∀ bits ∈ records, bits.length = width) :
    (Encoding.encodeList id records).length + [false].length =
      (2 * width + 2) * records.length + 2 := by
  have hlen : (Encoding.encodeList id records).length =
      (2 * width + 2) * records.length + 1 := by
    induction records with
    | nil => rfl
    | cons bits rest ih =>
        have hbits := hw bits (by simp)
        have hrest := ih (fun item hi => hw item (by simp [hi]))
        simp only [Encoding.length_encodeList_cons, id_eq, hbits, hrest,
          List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
  rw [hlen]
  simp only [List.length_cons, List.length_nil]

end Sudoku.GreedyBoundedRecordLoop

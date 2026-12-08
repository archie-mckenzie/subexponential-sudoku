import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-!
# Finite-domain execution of a fixed record-map loop

This is a composition lemma for actual instruction executions. The callback
has one fixed instruction table. Its trace obligation is required only on
records occurring in the supplied input, so callers can establish array
index bounds once for the finite mask enumeration.
-/

namespace Sudoku.DPRecordMapLoop

open OAI.Algorithms.SubexponentialSAT
open StructuredCalls RecordPrograms

variable {r s : ℕ}

/-- A trace contract restricted to the records in the current input. -/
def OnRecords (p : Ports r s) (callback : Cmd r s)
    (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (records : List (List Bool)) : Prop :=
  ∀ bits ∈ records, ∀ (tail : List Bool) (base : State r s), invariant base →
    ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧ invariant next ∧
      effect bits base next ∧
      Eval callback n (state p base false true false tail bits.reverse)
        (state p next false true false tail [])

theorem loop_run (p : Ports r s) (callback : Cmd r s)
    (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (records : List (List Bool))
    (contract : OnRecords p callback cost invariant effect records)
    (suffix : List Bool) (base : State r s) (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits (fun _ => false) effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true false suffix []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, .nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ :=
        contract bits (by simp) tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hbranch : Eval
          (.ite p.found (atom (.set p.tag false))
            (atom (.pop p.source p.tag p.present))) 2
          (state p middle false true false tail [])
          (afterTag p middle rest suffix) := by
        apply Eval.ite_false (by simp)
        exact pop_list_eval p middle rest suffix false true
      have htail : OnRecords p callback cost invariant effect rest := by
        intro a ha
        exact contract a (by simp [ha])
      obtain ⟨m, next, hm, hnext, hvisit, hrest⟩ := ih htail middle hmiddle
      refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next,
        ?_, hnext, .miss rfl heffect hvisit, ?_⟩
      · simp only [budget]
        omega
      · exact Eval.while_true (by simp [afterTag])
          (hreader.seq (hcallback.seq hbranch)) hrest

/-- The list tags, escaping, callback instructions and final failed guard
are all included in this actual source execution. -/
theorem iterate_run (p : Ports r s) (callback : Cmd r s)
    (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop)
    (records : List (List Bool))
    (contract : OnRecords p callback cost invariant effect records)
    (suffix : List Bool) (base : State r s) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits (fun _ => false) effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true false suffix []) := by
  obtain ⟨n, next, hn, hnext, hvisit, hloop⟩ :=
    loop_run p callback cost invariant effect records contract suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hvisit, ?_⟩
  exact (set_found_eval p base v pr f false _ []).seq
    ((pop_list_eval p base records suffix v pr).seq hloop)

/-- Since emitted records are prepended, a scan produces them in reverse
order. Feeding masks in decreasing numeric order yields an increasing table. -/
def prependFold (emit : List Bool → List Bool) : List (List Bool) → List Bool → List Bool
  | [], output => output
  | bits :: rest, output => prependFold emit rest (emit bits ++ output)

theorem visits_output (effect : List Bool → State r s → State r s → Prop)
    (emit : List Bool → List Bool) (output : Fin s)
    (hstep : ∀ bits a b, effect bits a b →
      b.stacks output = emit bits ++ a.stacks output)
    {records : List (List Bool)} {a b : State r s}
    (hvisit : Visits (fun _ => false) effect records a b) :
    b.stacks output = prependFold emit records (a.stacks output) := by
  induction hvisit with
  | nil => rfl
  | hit ht => simp at ht
  | @miss bits rest base middle next _ heffect _ ih =>
      simpa only [prependFold, hstep bits base middle heffect] using ih

theorem prependFold_append (emit : List Bool → List Bool)
    (records : List (List Bool)) (left right : List Bool) :
    prependFold emit records (left ++ right) =
      prependFold emit records left ++ right := by
  induction records generalizing left with
  | nil => rfl
  | cons bits rest ih =>
      simpa only [prependFold, List.append_assoc] using (ih (emit bits ++ left))

theorem prependFold_eq (emit : List Bool → List Bool)
    (records : List (List Bool)) (output : List Bool) :
    prependFold emit records output =
      (records.reverse.map emit).flatten ++ output := by
  induction records generalizing output with
  | nil => simp [prependFold]
  | cons bits rest ih =>
      simp [prependFold, ih, List.reverse_cons, List.map_append, List.flatten_append,
        List.append_assoc]

theorem budget_le (cost : List Bool → ℕ) (records : List (List Bool))
    (W C : ℕ) (hwidth : ∀ bits ∈ records, bits.length ≤ W)
    (hcost : ∀ bits ∈ records, cost bits ≤ C) :
    budget cost records ≤ records.length * (6 * W + C + 7) := by
  induction records with
  | nil => simp [budget]
  | cons bits rest ih =>
      have hw := hwidth bits (by simp)
      have hc := hcost bits (by simp)
      have ht := ih (fun b hb => hwidth b (by simp [hb]))
        (fun b hb => hcost b (by simp [hb]))
      simp only [budget, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

end Sudoku.DPRecordMapLoop

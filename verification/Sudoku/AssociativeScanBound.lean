import OAI.Algorithms.SubexponentialSAT.Subexp.SelectorProgram

/-!
# Length and execution bounds for associative table scans

The existing fixed first-match program leaves an unread table suffix. The
proof below tracks the length of that actual suffix, so a caller can charge
its cleanup and reuse the scratch stacks. No lookup is treated as one step.
-/

namespace Sudoku.AssociativeScanBound

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpRecordScan Subexp.SelectorProgram

private theorem lookup_cons_eq (query value : List Bool)
    (rest : List (List Bool × List Bool)) :
    ((query, value) :: rest).lookup query = some value := by simp

private theorem lookup_cons_ne (query key value : List Bool)
    (rest : List (List Bool × List Bool)) (h : key ≠ query) :
    ((key, value) :: rest).lookup query = rest.lookup query := by
  simp [List.lookup_cons, beq_false_of_ne (Ne.symm h)]

private theorem ready_nil_guard (regs : Fin 5 → Bool) (query : List Bool) :
    (ready regs [] query).regs 1 = false := by
  simp [ready, rawRecords, recordState, readRegs]

private theorem ready_cons_guard (regs : Fin 5 → Bool) (key value query : List Bool)
    (records : List (List Bool × List Bool)) :
    (ready regs ((key, value) :: records) query).regs 1 = true := by
  cases key <;> simp [ready, rawRecords, Encoding.frame, recordState, readRegs]

theorem rawRecords_tail_length_le (key value : List Bool)
    (records : List (List Bool × List Bool)) :
    (rawRecords records).length ≤ (rawRecords ((key, value) :: records)).length := by
  simp only [rawRecords, List.flatMap_cons, List.length_append]
  omega

/-- An actual first-match execution, including a bound for the unread
physical suffix. This is the suffix subsequently consumed by cleanup. -/
theorem scan_eval_bounded (query : List Bool) (records : List (List Bool × List Bool))
    (regs : Fin 5 → Bool) (hflag : regs 4 = false) :
    ∃ n ≤ scanBudget query records, ∃ regs' tail,
      Eval scan n (ready regs records query)
        (recordState regs' tail [] query.reverse [] [] (framedResult (records.lookup query))) ∧
      regs' 4 = (records.lookup query).isSome ∧
      tail.length ≤ (rawRecords records).length := by
  induction records generalizing regs with
  | nil =>
      refine ⟨1, le_rfl, readRegs regs 0 1 none, [], ?_, ?_, by simp⟩
      · simpa [scan, ready, rawRecords, framedResult] using
          (Eval.while_false (test := (1 : Fin 5)) (body := body)
            (a := ready regs [] query) (ready_nil_guard regs query))
      · simpa [readRegs] using hflag
  | cons p records ih =>
      rcases p with ⟨key, value⟩
      let rr := readRegs regs 0 1 (rawRecords ((key, value) :: records)).head?
      obtain ⟨n, hn, middle, hrecord, hanswer⟩ :=
        oneRecord_eval rr key query value (rawRecords records) []
      have hstart : recordState rr
          (Encoding.frame key ++ (Encoding.frame value ++ rawRecords records))
          [] query.reverse [] [] [] = ready regs ((key, value) :: records) query := by
        simp [ready, rr, rawRecords, List.append_assoc]
      rw [hstart] at hrecord
      by_cases hkey : key = query
      · subst key
        have hm : middle 4 = true := by simpa using hanswer
        have hrec : Eval oneRecord n (ready regs ((query, value) :: records) query)
            (recordState middle (rawRecords records) [] query.reverse [] [] (Encoding.frame value)) := by
          simpa using hrecord
        have hcontrol : Eval continueOrStop 2
            (recordState middle (rawRecords records) [] query.reverse [] [] (Encoding.frame value))
            (recordState (Function.update middle 1 false) (rawRecords records)
              [] query.reverse [] [] (Encoding.frame value)) := by
          exact Eval.ite_true hm (stop_eval middle _ _ _)
        have hend : Eval scan 1
            (recordState (Function.update middle 1 false) (rawRecords records)
              [] query.reverse [] [] (Encoding.frame value))
            (recordState (Function.update middle 1 false) (rawRecords records)
              [] query.reverse [] [] (Encoding.frame value)) := by
          apply Eval.while_false
          simp []
        have hrun := Eval.while_true (ready_cons_guard regs query value query records)
          (Eval.seq hrec hcontrol) hend
        refine ⟨(n + 2) + 1 + 1, ?_, Function.update middle 1 false,
          rawRecords records, ?_, ?_, rawRecords_tail_length_le query value records⟩
        · simp only [scanBudget]
          omega
        · simpa only [scan, body, lookup_cons_eq, framedResult, Option.map_some, Option.getD_some]
            using hrun
        · simpa [lookup_cons_eq] using hm
      · have hm : middle 4 = false := by simpa [hkey] using hanswer
        have hrec : Eval oneRecord n (ready regs ((key, value) :: records) query)
            (recordState middle (rawRecords records) [] query.reverse [] [] []) := by
          simpa [hkey] using hrecord
        have hcontrol : Eval continueOrStop 2
            (recordState middle (rawRecords records) [] query.reverse [] [] [])
            (ready middle records query) := by
          exact Eval.ite_false hm (peek_eval middle _ _ _)
        obtain ⟨m, hmBound, final, tail, hrest, hfinal, htail⟩ := ih middle hm
        have hrun := Eval.while_true (ready_cons_guard regs key value query records)
          (Eval.seq hrec hcontrol) hrest
        refine ⟨(n + 2) + m + 1, ?_, final, tail, ?_, ?_,
          htail.trans (rawRecords_tail_length_le key value records)⟩
        · simp only [scanBudget]
          omega
        · simpa only [scan, body, lookup_cons_ne query key value records hkey] using hrun
        · simpa only [lookup_cons_ne query key value records hkey] using hfinal

/-- The actual scan budget is linear in the table's number of records and
in the bit widths of its keys, values, and query. -/
theorem scanBudget_le (K W : ℕ) (query : List Bool)
    (records : List (List Bool × List Bool))
    (hwidth : ∀ p ∈ records, p.1.length ≤ K ∧ p.2.length ≤ W) :
    scanBudget query records ≤
      1 + records.length * (17 * K + 9 * query.length + 13 * W + 40) := by
  induction records with
  | nil => simp [scanBudget]
  | cons p records ih =>
      obtain ⟨hk, hw⟩ := hwidth p (by simp)
      have ht := ih (fun q hq => hwidth q (by simp [hq]))
      rcases p with ⟨key, value⟩
      simp only [scanBudget, recordCost, List.length_cons] at *
      nlinarith

/-- Both keys and values are escaped exactly once in this physical table. -/
theorem rawRecords_length_le (K W : ℕ) (records : List (List Bool × List Bool))
    (hwidth : ∀ p ∈ records, p.1.length ≤ K ∧ p.2.length ≤ W) :
    (rawRecords records).length ≤ records.length * (2 * K + 2 * W + 2) := by
  induction records with
  | nil => simp [rawRecords]
  | cons p records ih =>
      obtain ⟨hk, hw⟩ := hwidth p (by simp)
      have ht := ih (fun q hq => hwidth q (by simp [hq]))
      rcases p with ⟨key, value⟩
      simp only [rawRecords, List.flatMap_cons, List.length_append,
        Encoding.length_frame, List.length_cons] at *
      nlinarith

/-- A caller that tracks only serialized table size and query width can use
this uniform bound. The factor includes every parsing and comparison step. -/
theorem scanBudget_le_input (query : List Bool)
    (records : List (List Bool × List Bool)) :
    scanBudget query records ≤
      40 * ((rawRecords records).length + 1) * (query.length + 1) := by
  induction records with
  | nil => simp [scanBudget, rawRecords]; omega
  | cons p records ih =>
      rcases p with ⟨key, value⟩
      have hrecord : recordCost key query value + 4 ≤
          40 * (2 * key.length + 2 * value.length + 2) * (query.length + 1) := by
        have hp : 80 * query.length ≤
            40 * (2 * key.length + 2 * value.length + 2) * query.length :=
          Nat.mul_le_mul_right _ (by omega)
        unfold recordCost
        nlinarith
      calc
        scanBudget query ((key, value) :: records) ≤
            40 * (2 * key.length + 2 * value.length + 2) * (query.length + 1) +
              40 * ((rawRecords records).length + 1) * (query.length + 1) :=
          Nat.add_le_add hrecord ih
        _ = _ := by
          simp only [rawRecords, List.flatMap_cons, List.length_append, Encoding.length_frame]
          ring

end Sudoku.AssociativeScanBound

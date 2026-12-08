import Sudoku.CallWorkspace
import Sudoku.GreedyColumnSemantics
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile

/-!
A fixed program scans framed incidence rows and counts a requested column.
The column index is a runtime unary word, preserved across the scan. Every
row delimiter, index copy, bit skip, selected-bit test and discarded bit is
included in the actual structured execution.
-/

namespace Sudoku.GreedyDegreeRecordsProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 6
abbrev Code := Cmd 3 6

def data (v p f : Bool) (source payload query counter tmp degree : List Bool) : Data :=
  ⟨![v, p, f], ![source, payload, query, counter, tmp, degree]⟩

abbrev atom (a : StructuredProgram.Atom 3 6) : Code := .base (.atom a)

abbrev copyQuery : Code := .call (StackRoutines.copyProgram 2 3 4 0 1)
abbrev skipQuery : Code := .call (ArrayPrograms.countedSkipProgram 3 1 4 0 1)
abbrev clearPayload : Code := .call (StackRoutines.clearProgram 1 0 1)
abbrev increment : Code := .ite 0 (atom (.push 5 0)) (.base .skip)
abbrev callback : Code := .seq copyQuery (.seq skipQuery
  (.seq (atom (.pop 1 0 1)) (.seq increment
    (.seq clearPayload (atom (.set 1 true))))))

def addBit (b : Bool) (degree : List Bool) : List Bool :=
  if b then true :: degree else degree

def columnBit (q : ℕ) (row : List Bool) : Bool :=
  ((row.reverse.drop q).head?).getD false

private theorem copyQuery_eval (v p f : Bool) (src row query degree : List Bool) :
    Eval copyQuery (7 * query.length + 5)
      (data v p f src row query [] [] degree)
      (data false false f src row query query [] degree) := by
  have h := copy_eval (data v p f src row query [] [] degree) 2 3 4 0 1
    (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy (data v p f src row query [] [] degree) 2 3 0 1 =
      data false false f src row query query [] degree := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [afterCopy, data, readRegs]
    · funext i
      fin_cases i <;> simp [afterCopy, data, StackRoutines.copyStacks]
  rw [he] at h
  exact h

private theorem skipQuery_eval (v p f : Bool) (src segment rest query degree : List Bool)
    (hq : query.length = segment.length) :
    Eval skipQuery (6 * segment.length + 5)
      (data v p f src (segment ++ rest) query query [] degree)
      (data false false f src rest query [] [] degree) := by
  let a := data v p f src (segment ++ rest) query query [] degree
  let after : Data := ⟨readRegs a.regs 0 1 none,
    ArrayPrograms.countedSkipStacks 3 1 rest a.stacks⟩
  have h := ArrayPrograms.countedSkipProgram_trace (r := 3) (s := 6) 3 1 4 0 1
    (by decide) (by decide) (by decide) (by decide) segment rest query
    a.regs a.stacks rfl rfl hq rfl
  have hh := StackRoutines.halt_after_trace _ h 6 rfl rfl
  have run : Eval skipQuery (6 * segment.length + 5) a after := by
    apply Eval.call
    simpa only [after, ArrayPrograms.countedSkipResult, StructuredProgram.State.withPC,
      ArrayPrograms.countedSkipProgram, Nat.add_assoc] using hh
  have he : after = data false false f src rest query [] [] degree := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [after, a, data, readRegs]
    · funext i
      fin_cases i <;> simp [after, a, ArrayPrograms.countedSkipStacks, data]
  rw [he] at run
  exact run

private theorem popPayload_eval (v p f : Bool) (src row query degree : List Bool) :
    Eval (atom (.pop 1 0 1)) 1 (data v p f src row query [] [] degree)
      (data (row.head?.getD false) row.head?.isSome f src row.tail query [] [] degree) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 3) (s := 6) 1 0 1)
    (data v p f src row query [] [] degree))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs]
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

private theorem increment_eval (v p f : Bool) (src row query degree : List Bool) :
    Eval increment (if v then 2 else 1) (data v p f src row query [] [] degree)
      (data v p f src row query [] [] (addBit v degree)) := by
  cases v with
  | false => exact Eval.ite_false rfl (Eval.base (.skip _))
  | true =>
    apply Eval.ite_true rfl
    have h := Eval.base (StructuredProgram.Eval.atom
      (StructuredProgram.Atom.push (r := 3) (s := 6) 5 0)
      (data true p f src row query [] [] degree))
    convert h using 1
    apply state_ext
    · rfl
    · funext i
      fin_cases i <;> simp [data, addBit, StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr]

private theorem clearPayload_eval (v p f : Bool) (src row query degree : List Bool) :
    Eval clearPayload (2 * row.length + 3) (data v p f src row query [] [] degree)
      (data false false f src [] query [] [] degree) := by
  have h := CallWorkspace.clearOne_eval (1 : Fin 6) (0 : Fin 3) 1
    (data v p f src row query [] [] degree)
  have he : CallWorkspace.clearedOne 1 0 1 (data v p f src row query [] [] degree) =
      data false false f src [] query [] [] degree := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, data, readRegs]
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, data]
  rw [he] at h
  exact h

private theorem setPresent_eval (f : Bool) (src query degree : List Bool) :
    Eval (atom (.set 1 true)) 1 (data false false f src [] query [] [] degree)
      (data false true f src [] query [] [] degree) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 6) 1 true)
    (data false false f src [] query [] [] degree))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · rfl

/-- The callback reads one actual selected bit and consumes the whole row. -/
theorem callback_eval (src row query degree : List Bool) (f : Bool)
    (hq : query.length ≤ row.length) :
    ∃ n, n ≤ 13 * query.length + 2 * row.length + 17 ∧
      Eval callback n (data false true f src row.reverse query [] [] degree)
        (data false true f src [] query [] []
          (addBit (columnBit query.length row) degree)) := by
  let segment := row.reverse.take query.length
  let rest := row.reverse.drop query.length
  have hlen : segment.length = query.length := by
    simp [segment, List.length_take, Nat.min_eq_left hq]
  have hrow : row.reverse = segment ++ rest := by
    exact (List.take_append_drop query.length row.reverse).symm
  have h₁ := copyQuery_eval false true f src row.reverse query degree
  have h₂ := skipQuery_eval false false f src segment rest query degree hlen.symm
  rw [← hrow] at h₂
  have h₃ := popPayload_eval false false f src rest query degree
  have h₄ := increment_eval (rest.head?.getD false) rest.head?.isSome f
    src rest.tail query degree
  have h₅ := clearPayload_eval (rest.head?.getD false) rest.head?.isSome f
    src rest.tail query (addBit (rest.head?.getD false) degree)
  have h₆ := setPresent_eval f src query (addBit (rest.head?.getD false) degree)
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))
  refine ⟨_, ?_, h⟩
  have ht : rest.tail.length ≤ row.length := by
    have htail : rest.tail.length ≤ rest.length := by simp [List.length_tail]
    have hdrop : rest.length ≤ row.length := by simp [rest, List.length_drop]
    omega
  split <;> omega

/-- Record parser ports; all remaining stacks have fixed auxiliary roles. -/
def ports : RecordPrograms.Ports 3 6 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev command : Code := RecordPrograms.iterate ports callback

def invariant (query : List Bool) (d : Data) : Prop :=
  d.stacks 2 = query ∧ d.stacks 3 = [] ∧ d.stacks 4 = []

def effect (q : ℕ) (row : List Bool) (a b : Data) : Prop :=
  b.stacks 5 = addBit (columnBit q row) (a.stacks 5)

private theorem recordState_eq_data (base : Data) (v p f : Bool)
    (src payload query : List Bool) (hi : invariant query base) :
    RecordPrograms.state ports base v p f src payload =
      data v p f src payload query [] [] (base.stacks 5) := by
  apply state_ext
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data]
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data, hi.1, hi.2.1, hi.2.2]

private theorem callback_contract (query : List Bool) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (fun row => 13 * query.length + 2 * row.length + 17)
      (invariant query) (effect query.length) (fun row => query.length ≤ row.length) := by
  intro row tail base hv hi
  obtain ⟨n, hn, hr⟩ := callback_eval tail row query (base.stacks 5) false hv
  let next := data false true false tail [] query [] []
    (addBit (columnBit query.length row) (base.stacks 5))
  have hninv : invariant query next := ⟨rfl, rfl, rfl⟩
  refine ⟨n, next, hn, hninv, rfl, ?_⟩
  rw [recordState_eq_data base false true false tail row.reverse query hi,
    recordState_eq_data next false true false tail [] query hninv]
  exact hr

private theorem unread_false (rows : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) rows suffix = suffix := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simpa [RecordPrograms.unread] using ih

/-- The scanner is a fixed bit program; the row count and column number are
runtime data. This execution includes parsing and index lookup for every row. -/
theorem command_eval (rows : List (List Bool)) (query degree suffix : List Bool)
    (valid : ∀ row ∈ rows, query.length ≤ row.length) :
    ∃ n next, n ≤ 3 + RecordPrograms.budget
        (fun row => 13 * query.length + 2 * row.length + 17) rows ∧
      invariant query next ∧
      RecordPrograms.Visits (fun _ => false) (effect query.length) rows
        (data false false false [] [] query [] [] degree) next ∧
      Eval command n
        (data false false false (Encoding.encodeList id rows ++ suffix) [] query [] [] degree)
        (data false true false suffix [] query [] [] (next.stacks 5)) := by
  let base := data false false false [] [] query [] [] degree
  have hb : invariant query base := ⟨rfl, rfl, rfl⟩
  obtain ⟨n, next, hn, hi, hv, hr⟩ := RecordPrograms.iterate_run_with_on ports callback
    (fun _ => false) (fun row => 13 * query.length + 2 * row.length + 17)
    (invariant query) (effect query.length) (fun row => query.length ≤ row.length)
    (callback_contract query) rows suffix base valid hb false false false
  refine ⟨n, next, hn, hi, hv, ?_⟩
  rw [recordState_eq_data base false false false _ [] query hb,
    recordState_eq_data next false true _ _ [] query hi] at hr
  have hany : rows.any (fun _ => false) = false := by simp
  simpa [base, data, command, unread_false, hany] using hr

/-- The selected-column count; this is the semantic result, not a cost model. -/
def countColumn (q : ℕ) (rows : List (List Bool)) : ℕ :=
  (rows.map (columnBit q)).count true

theorem countColumn_le (q : ℕ) (rows : List (List Bool)) :
    countColumn q rows ≤ rows.length := by
  simpa [countColumn] using (List.count_le_length (a := true) (l := rows.map (columnBit q)))

private theorem fold_addBit (q : ℕ) (rows : List (List Bool)) (degree : List Bool) :
    rows.foldl (fun acc row => addBit (columnBit q row) acc) degree =
      List.replicate (countColumn q rows) true ++ degree := by
  induction rows generalizing degree with
  | nil => simp [countColumn]
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    cases hb : columnBit q row <;>
      simp [countColumn, hb, addBit, List.replicate_succ',
        List.append_assoc]

theorem command_eval_count (rows : List (List Bool)) (query degree suffix : List Bool)
    (valid : ∀ row ∈ rows, query.length ≤ row.length) :
    ∃ n, n ≤ 3 + RecordPrograms.budget
        (fun row => 13 * query.length + 2 * row.length + 17) rows ∧
      Eval command n
        (data false false false (Encoding.encodeList id rows ++ suffix) [] query [] [] degree)
        (data false true false suffix [] query [] []
          (List.replicate (countColumn query.length rows) true ++ degree)) := by
  obtain ⟨n, next, hn, hi, hv, hr⟩ := command_eval rows query degree suffix valid
  have hout := RecordPrograms.Visits.fold_of_false hv (by simp)
    (fun d => d.stacks 5) (fun acc row => addBit (columnBit query.length row) acc)
    (fun _ _ _ h => h)
  rw [fold_addBit] at hout
  change next.stacks 5 = List.replicate (countColumn query.length rows) true ++ degree at hout
  rw [hout] at hr
  exact ⟨n, hn, hr⟩

theorem budget_le (w q : ℕ) (rows : List (List Bool))
    (hq : q ≤ w) (hw : ∀ row ∈ rows, row.length ≤ w) :
    RecordPrograms.budget (fun row => 13 * q + 2 * row.length + 17) rows ≤
      rows.length * (21 * w + 24) := by
  induction rows with
  | nil => simp [RecordPrograms.budget]
  | cons row rows ih =>
    have hrow := hw row (by simp)
    have ht := ih (fun r hr => hw r (by simp [hr]))
    simp only [RecordPrograms.budget, List.length_cons]
    nlinarith

abbrev program := StructuredCalls.compiled command 0 5

/-- Actual finite-program execution with a width-polynomial cost per row. -/
theorem program_runs (w : ℕ) (rows : List (List Bool)) (query degree suffix : List Bool)
    (hq : query.length ≤ w) (valid : ∀ row ∈ rows, query.length ≤ row.length)
    (hw : ∀ row ∈ rows, row.length ≤ w) :
    BitProgram.RunsIn program (4 + rows.length * (21 * w + 24))
      ((data false false false (Encoding.encodeList id rows ++ suffix) [] query [] [] degree).withPC
        (some program.entry))
      ((data false true false suffix [] query [] []
        (List.replicate (countColumn query.length rows) true ++ degree)).withPC none) := by
  obtain ⟨n, hn, hr⟩ := command_eval_count rows query degree suffix valid
  have hb := budget_le w query.length rows hq hw
  exact ⟨n + 1, by omega, StructuredCalls.compiled_halt_trace hr 0 5⟩

/-- The same fixed scanner runs on the upstream primitive machine. The
compiler multiplier depends only on this program, not on the row family. -/
theorem primitive_runs (w : ℕ) (rows : List (List Bool)) (query degree suffix : List Bool)
    (hq : query.length ≤ w) (valid : ∀ row ∈ rows, query.length ≤ row.length)
    (hw : ∀ row ∈ rows, row.length ≤ w) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (4 + rows.length * (21 * w + 24)))
      (BitProgram.primitiveCfg program
        ((data false false false (Encoding.encodeList id rows ++ suffix) [] query [] [] degree).withPC
          (some program.entry)))
      (BitProgram.primitiveCfg program
        ((data false true false suffix [] query [] []
          (List.replicate (countColumn query.length rows) true ++ degree)).withPC none)) :=
  BitProgram.primitive_execution program (program_runs w rows query degree suffix hq valid hw)

/-- With actual distinct incidence rows, the output is exactly the finite
family degree used by the verified greedy construction. -/
theorem program_degree_runs {width : ℕ} (members : List (Finset (Fin width)))
    (hn : members.Nodup) (q : Fin width) :
    BitProgram.RunsIn program (4 + members.length * (21 * width + 24))
      ((data false false false
        (Encoding.encodeList id (members.map GreedyColumnSemantics.incidenceRow))
        [] (List.replicate q.val false) [] [] []).withPC (some program.entry))
      ((data false true false [] [] (List.replicate q.val false) [] []
        (List.replicate (GreedyContainers.degree members.toFinset q) true)).withPC none) := by
  have hrows := GreedyColumnSemantics.incidenceRows_width members
  have hq : (List.replicate q.val false).length ≤ width := by
    simpa only [List.length_replicate] using q.isLt.le
  have hv : ∀ row ∈ members.map GreedyColumnSemantics.incidenceRow,
      (List.replicate q.val false).length ≤ row.length := by
    intro row hr
    rw [hrows row hr]
    exact hq
  have hw : ∀ row ∈ members.map GreedyColumnSemantics.incidenceRow, row.length ≤ width :=
    fun row hr => (hrows row hr).le
  have hc : countColumn q.val (members.map GreedyColumnSemantics.incidenceRow) =
      GreedyContainers.degree members.toFinset q :=
    GreedyColumnSemantics.count_read_rows members hn q
  simpa [hc] using program_runs width (members.map GreedyColumnSemantics.incidenceRow)
    (List.replicate q.val false) [] [] hq hv hw

end Sudoku.GreedyDegreeRecordsProgram

import Sudoku.CallWorkspace
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives

/-!
# Counting serialized candidate records with physical instructions

A preserving copy supplies the scan. The record parser reads every tag and
escaped payload bit; the callback clears that payload and pushes one true
bit on the remaining-record counter. The input stream and all other caller
fields remain available for the subsequent weight-attachment pass.
-/

namespace Sudoku.CanonicalRecordCountProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 10
abbrev Code := Cmd 3 10

def data (v p f : Bool)
    (src countSource payload remaining processed weight output work tmp scratch : List Bool) : Data :=
  ⟨![v, p, f], ![src, countSource, payload, remaining, processed, weight, output, work, tmp, scratch]⟩

abbrev atom (a : StructuredProgram.Atom 3 10) : Code := .base (.atom a)

abbrev copyInput : Code := .call (StackRoutines.copyProgram 0 1 8 0 1)

abbrev callback : Code := .seq (CallWorkspace.clearOne 2 0 1)
  (.seq (atom (.set 0 true)) (.seq (atom (.push 3 0))
    (.seq (atom (.set 0 false)) (atom (.set 1 true)))))

def ports : RecordPrograms.Ports 3 10 where
  tag := 0
  present := 1
  found := 2
  source := 1
  payload := 2
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev scan : Code := RecordPrograms.iterate ports callback
abbrev command : Code := .seq copyInput scan

private theorem setValue_eval (v p f b : Bool)
    (src countSource payload remaining processed weight output work tmp scratch : List Bool) :
    Eval (atom (.set 0 b)) 1
      (data v p f src countSource payload remaining processed weight output work tmp scratch)
      (data b p f src countSource payload remaining processed weight output work tmp scratch) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 10) 0 b)
    (data v p f src countSource payload remaining processed weight output work tmp scratch))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · rfl

private theorem setPresent_eval (v p f b : Bool)
    (src countSource payload remaining processed weight output work tmp scratch : List Bool) :
    Eval (atom (.set 1 b)) 1
      (data v p f src countSource payload remaining processed weight output work tmp scratch)
      (data v b f src countSource payload remaining processed weight output work tmp scratch) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 10) 1 b)
    (data v p f src countSource payload remaining processed weight output work tmp scratch))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · rfl

private theorem pushCount_eval (v p f : Bool)
    (src countSource payload remaining processed weight output work tmp scratch : List Bool) :
    Eval (atom (.push 3 0)) 1
      (data v p f src countSource payload remaining processed weight output work tmp scratch)
      (data v p f src countSource payload (v :: remaining) processed weight output work tmp scratch) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.push (r := 3) (s := 10) 3 0)
    (data v p f src countSource payload remaining processed weight output work tmp scratch))
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

/-- Clearing the complete parsed payload and creating one counter bit are paid. -/
theorem callback_eval (row : List Bool) (f : Bool)
    (src countSource remaining processed weight output work tmp scratch : List Bool) :
    Eval callback (2 * row.length + 7)
      (data false true f src countSource row.reverse remaining processed weight output work tmp scratch)
      (data false true f src countSource [] (true :: remaining)
        processed weight output work tmp scratch) := by
  let a := data false true f src countSource row.reverse remaining
    processed weight output work tmp scratch
  have h₁ := CallWorkspace.clearOne_eval (2 : Fin 10) (0 : Fin 3) 1 a
  have ha : CallWorkspace.clearedOne 2 0 1 a =
      data false false f src countSource [] remaining processed weight output work tmp scratch := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, a, data, readRegs]
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, a, data]
  rw [ha] at h₁
  have h₂ := setValue_eval false false f true src countSource [] remaining
    processed weight output work tmp scratch
  have h₃ := pushCount_eval true false f src countSource [] remaining
    processed weight output work tmp scratch
  have h₄ := setValue_eval true false f false src countSource [] (true :: remaining)
    processed weight output work tmp scratch
  have h₅ := setPresent_eval false false f true src countSource [] (true :: remaining)
    processed weight output work tmp scratch
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  convert h using 1 <;> (try simp [a, data]) <;> omega

/-- The fields untouched by the counting iterator. -/
def invariant (src processed weight output work tmp scratch : List Bool) (a : Data) : Prop :=
  a.stacks 0 = src ∧ a.stacks 4 = processed ∧ a.stacks 5 = weight ∧
    a.stacks 6 = output ∧ a.stacks 7 = work ∧ a.stacks 8 = tmp ∧ a.stacks 9 = scratch

def effect (_row : List Bool) (a b : Data) : Prop :=
  b.stacks 3 = true :: a.stacks 3

private theorem recordState_eq_data (base : Data) (v p f : Bool)
    (countSource payload src processed weight output work tmp scratch : List Bool)
    (hi : invariant src processed weight output work tmp scratch base) :
    RecordPrograms.state ports base v p f countSource payload =
      data v p f src countSource payload (base.stacks 3)
        processed weight output work tmp scratch := by
  rcases hi with ⟨h₀, h₄, h₅, h₆, h₇, h₈, h₉⟩
  apply state_ext
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data]
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data, h₀, h₄, h₅, h₆, h₇, h₈, h₉]

private theorem callback_contract (src processed weight output work tmp scratch : List Bool) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (fun row => 2 * row.length + 7)
      (invariant src processed weight output work tmp scratch) effect (fun _ => True) := by
  intro row tail base _ hi
  let next := data false true false src tail [] (true :: base.stacks 3)
    processed weight output work tmp scratch
  have hninv : invariant src processed weight output work tmp scratch next :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨2 * row.length + 7, next, le_rfl, hninv, rfl, ?_⟩
  rw [recordState_eq_data base false true false tail row.reverse
      src processed weight output work tmp scratch hi,
    recordState_eq_data next false true false tail []
      src processed weight output work tmp scratch hninv]
  exact callback_eval row false src tail (base.stacks 3)
    processed weight output work tmp scratch

private theorem unread_false (rows : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) rows suffix = suffix := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simpa [RecordPrograms.unread] using ih

private theorem fold_count (rows : List (List Bool)) (remaining : List Bool) :
    rows.foldl (fun acc _ => true :: acc) remaining =
      List.replicate rows.length true ++ remaining := by
  induction rows generalizing remaining with
  | nil => rfl
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    simp [List.replicate_succ', List.append_assoc]

/-- A fixed parser loop counts every record, including the empty list. -/
theorem scan_eval (rows : List (List Bool)) (v p f : Bool)
    (src remaining processed weight output work tmp scratch : List Bool) :
    ∃ n, n ≤ 3 + RecordPrograms.budget (fun row => 2 * row.length + 7) rows ∧
      Eval scan n
        (data v p f src (Encoding.encodeList id rows) [] remaining
          processed weight output work tmp scratch)
        (data false true false src [] [] (List.replicate rows.length true ++ remaining)
          processed weight output work tmp scratch) := by
  let base := data false false false src [] [] remaining processed weight output work tmp scratch
  have hb : invariant src processed weight output work tmp scratch base :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n, next, hn, hi, hv, hr⟩ := RecordPrograms.iterate_run_with_on ports callback
    (fun _ => false) (fun row => 2 * row.length + 7)
    (invariant src processed weight output work tmp scratch) effect (fun _ => True)
    (callback_contract src processed weight output work tmp scratch) rows [] base
    (by simp) hb v p f
  have hout := RecordPrograms.Visits.fold_of_false hv (by simp)
    (fun d => d.stacks 3) (fun acc _ => true :: acc) (fun _ _ _ h => h)
  rw [fold_count] at hout
  change next.stacks 3 = List.replicate rows.length true ++ remaining at hout
  rw [recordState_eq_data base v p f _ [] src processed weight output work tmp scratch hb,
    recordState_eq_data next false true _ _ [] src processed weight output work tmp scratch hi,
    hout] at hr
  refine ⟨n, hn, ?_⟩
  have hany : rows.any (fun _ => false) = false := by simp
  simpa [scan, base, data, unread_false, hany] using hr

theorem budget_eq (rows : List (List Bool)) :
    RecordPrograms.budget (fun row => 2 * row.length + 7) rows =
      8 * (rows.map List.length).sum + 14 * rows.length := by
  induction rows with
  | nil => simp [RecordPrograms.budget]
  | cons row rows ih =>
    simp only [RecordPrograms.budget, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private theorem copyInput_eval (v p f : Bool)
    (src remaining processed weight output work scratch : List Bool) :
    Eval copyInput (7 * src.length + 5)
      (data v p f src [] [] remaining processed weight output work [] scratch)
      (data false false f src src [] remaining processed weight output work [] scratch) := by
  let a := data v p f src [] [] remaining processed weight output work [] scratch
  have h := copy_eval a 0 1 8 0 1
    (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy a 0 1 0 1 =
      data false false f src src [] remaining processed weight output work [] scratch := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [afterCopy, a, data, readRegs]
    · funext i
      fin_cases i <;> simp [afterCopy, a, data, StackRoutines.copyStacks]
  rw [he] at h
  exact h

/-- The complete preserving copy and counting scan, with no supplied size advice. -/
theorem command_eval (rows : List (List Bool))
    (remaining processed weight output work scratch : List Bool) (v p f : Bool) :
    ∃ n, n ≤ 7 * (Encoding.encodeList id rows).length +
        8 * (rows.map List.length).sum + 14 * rows.length + 8 ∧
      Eval command n
        (data v p f (Encoding.encodeList id rows) [] [] remaining
          processed weight output work [] scratch)
        (data false true false (Encoding.encodeList id rows) [] []
          (List.replicate rows.length true ++ remaining)
          processed weight output work [] scratch) := by
  have hcopy := copyInput_eval v p f (Encoding.encodeList id rows)
    remaining processed weight output work scratch
  obtain ⟨n, hn, hscan⟩ := scan_eval rows false false f (Encoding.encodeList id rows)
    remaining processed weight output work [] scratch
  have h := hcopy.seq hscan
  rw [budget_eq] at hn
  refine ⟨7 * (Encoding.encodeList id rows).length + 5 + n, ?_, h⟩
  omega

abbrev program := compiled command (0 : Fin 10) 3

/-- Concrete finite-program execution: source0 is unchanged and counter3 is physical. -/
theorem program_runs (rows : List (List Bool))
    (remaining processed weight output work scratch : List Bool) (v p f : Bool) :
    RunsIn program
      (7 * (Encoding.encodeList id rows).length +
        8 * (rows.map List.length).sum + 14 * rows.length + 9)
      ((data v p f (Encoding.encodeList id rows) [] [] remaining
        processed weight output work [] scratch).withPC (some program.entry))
      ((data false true false (Encoding.encodeList id rows) [] []
        (List.replicate rows.length true ++ remaining)
        processed weight output work [] scratch).withPC none) := by
  obtain ⟨n, hn, hr⟩ := command_eval rows remaining processed weight output work scratch v p f
  exact ⟨n + 1, by omega, compiled_halt_trace hr 0 3⟩

end Sudoku.CanonicalRecordCountProgram

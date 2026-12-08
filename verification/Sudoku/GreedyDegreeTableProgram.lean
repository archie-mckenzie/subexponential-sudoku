import Sudoku.GreedyDegreeRecordsProgram
import Sudoku.GreedyScoreEmitProgram

/-!
A fixed outer record iterator materializes every candidate's degree score.
It copies the preserved incidence family, invokes the actual column scanner,
and streams one false-unary score record into an output buffer. Both the
candidate count and row count are runtime data.
-/

namespace Sudoku.GreedyDegreeTableProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 6 10
abbrev Code := Cmd 6 10

/-- Inner scratch ports 1, 3, 4 and the copy buffer 9 are empty between calls. -/
def data (v p c tag present found : Bool)
    (working query degree family source output : List Bool) : Data :=
  ⟨![v, p, c, tag, present, found],
    ![working, [], query, [], [], degree, family, source, output, []]⟩

abbrev atom (a : StructuredProgram.Atom 6 10) : Code := .base (.atom a)
def register (i : Fin 3) : Fin 6 := i.castLE (by decide)
def columnStack (i : Fin 6) : Fin 10 := i.castLE (by decide)
def emitStack : Fin 2 → Fin 10 := ![5, 8]

private theorem register_injective : Function.Injective register := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 6 => i.val) h)

private theorem columnStack_injective : Function.Injective columnStack := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 10 => i.val) h)

private theorem emitStack_injective : Function.Injective emitStack := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emitStack] at h ⊢

abbrev copyFamily : Code := .call (StackRoutines.copyProgram 6 0 9 0 1)
abbrev scanColumn : Code := .call (ProgramLinking.liftProgram
  GreedyDegreeRecordsProgram.program register columnStack)
abbrev emitScore : Code := .call (ProgramLinking.liftProgram
  GreedyScoreEmitProgram.program register emitStack)
abbrev clearQuery : Code := .call (StackRoutines.clearProgram 2 0 1)

abbrev callback : Code := .seq copyFamily (.seq (atom (.set 2 false))
  (.seq scanColumn (.seq emitScore (.seq clearQuery
    (.seq (atom (.set 3 false)) (atom (.set 4 true)))))))

private theorem copyFamily_eval (v p c tag present found : Bool)
    (query family source output : List Bool) :
    Eval copyFamily (7 * family.length + 5)
      (data v p c tag present found [] query [] family source output)
      (data false false c tag present found family query [] family source output) := by
  have h := copy_eval (data v p c tag present found [] query [] family source output)
    6 0 9 0 1 (by decide) (by decide) (by decide) (by decide) rfl
  have he : afterCopy (data v p c tag present found [] query [] family source output) 6 0 0 1 =
      data false false c tag present found family query [] family source output := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [afterCopy, data, readRegs]
    · funext i
      fin_cases i <;> simp [afterCopy, data, StackRoutines.copyStacks]
  rw [he] at h
  exact h

private theorem setConstant_eval (v p c tag present found : Bool)
    (working query degree family source output : List Bool) :
    Eval (atom (.set 2 false)) 1
      (data v p c tag present found working query degree family source output)
      (data v p false tag present found working query degree family source output) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 6) (s := 10) 2 false)
    (data v p c tag present found working query degree family source output))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]
  · rfl

private theorem embed_column (v p c tag present found : Bool)
    (working query degree family source output : List Bool) (frame : Data)
    (hr : ∀ i : Fin 3, frame.regs ⟨i.val + 3, by have := i.isLt; omega⟩ = (![tag, present, found] : Fin 3 → Bool) i)
    (hs : ∀ i : Fin 4, frame.stacks ⟨i.val + 6, by have := i.isLt; omega⟩ =
      (![family, source, output, []] : Fin 4 → List Bool) i) :
    embedState register columnStack frame
      (GreedyDegreeRecordsProgram.data v p c working [] query [] [] degree) =
      data v p c tag present found working query degree family source output := by
  apply embedState_eq register columnStack register_injective columnStack_injective
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    fin_cases j
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)
    · exact (hr 0).symm
    · exact (hr 1).symm
    · exact (hr 2).symm
  · intro j hj
    fin_cases j
    · exact False.elim (hj ⟨0, rfl⟩)
    · exact False.elim (hj ⟨1, rfl⟩)
    · exact False.elim (hj ⟨2, rfl⟩)
    · exact False.elim (hj ⟨3, rfl⟩)
    · exact False.elim (hj ⟨4, rfl⟩)
    · exact False.elim (hj ⟨5, rfl⟩)
    · exact (hs 0).symm
    · exact (hs 1).symm
    · exact (hs 2).symm
    · exact (hs 3).symm

private theorem scanColumn_eval (w : ℕ) (rows : List (List Bool)) (query source output : List Bool)
    (tag present found : Bool) (hq : query.length ≤ w)
    (valid : ∀ row ∈ rows, query.length ≤ row.length)
    (hw : ∀ row ∈ rows, row.length ≤ w) :
    ∃ n, n ≤ 4 + rows.length * (21 * w + 24) ∧
      Eval scanColumn n
        (data false false false tag present found (Encoding.encodeList id rows) query []
          (Encoding.encodeList id rows) source output)
        (data false true false tag present found [] query
          (List.replicate (GreedyDegreeRecordsProgram.countColumn query.length rows) true)
          (Encoding.encodeList id rows) source output) := by
  obtain ⟨n, hn, ht⟩ := GreedyDegreeRecordsProgram.program_runs w rows query [] [] hq valid hw
  let frame := data false false false tag present found (Encoding.encodeList id rows) query []
    (Encoding.encodeList id rows) source output
  have hr : ∀ i : Fin 3, frame.regs ⟨i.val + 3, by have := i.isLt; omega⟩ = (![tag, present, found] : Fin 3 → Bool) i := by
    intro i; fin_cases i <;> rfl
  have hs : ∀ i : Fin 4, frame.stacks ⟨i.val + 6, by have := i.isLt; omega⟩ =
      (![Encoding.encodeList id rows, source, output, []] : Fin 4 → List Bool) i := by
    intro i; fin_cases i <;> rfl
  have he := eval_call_lifted GreedyDegreeRecordsProgram.program register columnStack frame
    register_injective columnStack_injective ht
  try simp only [List.append_nil] at he
  rw [embed_column false false false tag present found (Encoding.encodeList id rows)
    query [] (Encoding.encodeList id rows) source output frame hr hs,
    embed_column false true false tag present found [] query
      (List.replicate (GreedyDegreeRecordsProgram.countColumn query.length rows) true)
      (Encoding.encodeList id rows) source output frame hr hs] at he
  exact ⟨n, hn, he⟩

private theorem emitScore_eval (tag present found : Bool)
    (query degree family source output : List Bool) :
    Eval emitScore (5 * degree.length + 6)
      (data false true false tag present found [] query degree family source output)
      (data false false true tag present found [] query [] family source
        ((GreedyScoreEmitProgram.record degree.length).reverse ++ output)) := by
  have h := GreedyScoreEmitProgram.call_eval register emitStack
    register_injective emitStack_injective
    (data false true false tag present found [] query degree family source output)
  have he : GreedyScoreEmitProgram.callResult register emitStack
      (data false true false tag present found [] query degree family source output) =
      data false false true tag present found [] query [] family source
        ((GreedyScoreEmitProgram.record degree.length).reverse ++ output) := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [GreedyScoreEmitProgram.callResult, register, emitStack, data, readRegs]
    · funext i
      fin_cases i <;> simp [GreedyScoreEmitProgram.callResult, register, emitStack, data]
  rw [he] at h
  exact h

private theorem clearQuery_eval (v p c tag present found : Bool)
    (query family source output : List Bool) :
    Eval clearQuery (2 * query.length + 3)
      (data v p c tag present found [] query [] family source output)
      (data false false c tag present found [] [] [] family source output) := by
  have h := CallWorkspace.clearOne_eval (2 : Fin 10) (0 : Fin 6) 1
    (data v p c tag present found [] query [] family source output)
  have he : CallWorkspace.clearedOne 2 0 1
      (data v p c tag present found [] query [] family source output) =
      data false false c tag present found [] [] [] family source output := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, data, readRegs]
    · funext i
      fin_cases i <;> simp [CallWorkspace.clearedOne, StackRoutines.clearStacks, data]
  rw [he] at h
  exact h

private theorem normalize_eval (v p c tag present found : Bool)
    (family source output : List Bool) :
    Eval (.seq (atom (.set 3 false)) (atom (.set 4 true))) 2
      (data v p c tag present found [] [] [] family source output)
      (data v p c false true found [] [] [] family source output) := by
  have h₁ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 6) (s := 10) 3 false)
    (data v p c tag present found [] [] [] family source output))
  have e₁ : (StructuredProgram.Atom.set (r := 6) (s := 10) 3 false).eval
      (data v p c tag present found [] [] [] family source output) =
      data v p c false present found [] [] [] family source output := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]
    · rfl
  rw [e₁] at h₁
  have h₂ := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 6) (s := 10) 4 true)
    (data v p c false present found [] [] [] family source output))
  have e₂ : (StructuredProgram.Atom.set (r := 6) (s := 10) 4 true).eval
      (data v p c false present found [] [] [] family source output) =
      data v p c false true found [] [] [] family source output := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]
    · rfl
  rw [e₂] at h₂
  exact h₁.seq h₂

def callbackBudget (w : ℕ) (rows : List (List Bool)) (query : List Bool) : ℕ :=
  7 * (Encoding.encodeList id rows).length + rows.length * (21 * w + 29) + 2 * query.length + 21

/-- Each callback invokes concrete finite programs; the bound covers family
copying, all column reads, unary score serialization, and query cleanup. -/
theorem callback_eval (w : ℕ) (rows : List (List Bool)) (query source output : List Bool)
    (v p c : Bool) (hq : query.length ≤ w)
    (valid : ∀ row ∈ rows, query.length ≤ row.length)
    (hw : ∀ row ∈ rows, row.length ≤ w) :
    ∃ n, n ≤ callbackBudget w rows query ∧
      Eval callback n
        (data v p c false true false [] query [] (Encoding.encodeList id rows) source output)
        (data false false true false true false [] [] [] (Encoding.encodeList id rows) source
          ((GreedyScoreEmitProgram.record
            (GreedyDegreeRecordsProgram.countColumn query.length rows)).reverse ++ output)) := by
  have h₁ := copyFamily_eval v p c false true false query (Encoding.encodeList id rows) source output
  have h₂ := setConstant_eval false false c false true false (Encoding.encodeList id rows)
    query [] (Encoding.encodeList id rows) source output
  obtain ⟨n, hn, h₃⟩ := scanColumn_eval w rows query source output false true false hq valid hw
  let degree := List.replicate (GreedyDegreeRecordsProgram.countColumn query.length rows) true
  have h₄ := emitScore_eval false true false query degree (Encoding.encodeList id rows) source output
  have h₅ := clearQuery_eval false false true false true false query (Encoding.encodeList id rows)
    source ((GreedyScoreEmitProgram.record degree.length).reverse ++ output)
  have h₆ := normalize_eval false false true false true false (Encoding.encodeList id rows)
    source ((GreedyScoreEmitProgram.record degree.length).reverse ++ output)
  have hr := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))
  have hd : degree.length = GreedyDegreeRecordsProgram.countColumn query.length rows := by simp [degree]
  have hc : GreedyDegreeRecordsProgram.countColumn query.length rows ≤ rows.length := by
    simpa [GreedyDegreeRecordsProgram.countColumn] using
      (List.count_le_length (a := true)
        (l := rows.map (GreedyDegreeRecordsProgram.columnBit query.length)))
  refine ⟨_, ?_, (by simpa only [hd] using hr)⟩
  dsimp [callbackBudget]
  nlinarith

def ports : RecordPrograms.Ports 6 10 where
  tag := 3
  present := 4
  found := 5
  source := 7
  payload := 2
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev iterate : Code := RecordPrograms.iterate ports callback

def invariant (family : List Bool) (d : Data) : Prop :=
  d.stacks 0 = [] ∧ d.stacks 1 = [] ∧ d.stacks 3 = [] ∧ d.stacks 4 = [] ∧
    d.stacks 5 = [] ∧ d.stacks 6 = family ∧ d.stacks 9 = []

def effect (rows : List (List Bool)) (query : List Bool) (a b : Data) : Prop :=
  b.stacks 8 = (GreedyScoreEmitProgram.record
    (GreedyDegreeRecordsProgram.countColumn query.length rows)).reverse ++ a.stacks 8

private theorem invariant_data (v p c tag present found : Bool)
    (query family source output : List Bool) :
    invariant family (data v p c tag present found [] query [] family source output) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem recordState_eq_data (base : Data) (tag present found : Bool)
    (source payload family : List Bool) (hi : invariant family base) :
    RecordPrograms.state ports base tag present found source payload =
      data (base.regs 0) (base.regs 1) (base.regs 2) tag present found [] payload []
        family source (base.stacks 8) := by
  rcases hi with ⟨h0, h1, h3, h4, h5, h6, h9⟩
  apply state_ext
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data]
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data, h0, h1, h3, h4, h5, h6, h9]

private theorem callback_contract (w : ℕ) (rows : List (List Bool))
    (hw : ∀ row ∈ rows, row.length = w) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (callbackBudget w rows) (invariant (Encoding.encodeList id rows))
      (effect rows) (fun query => query.length ≤ w) := by
  intro query tail base hq hi
  have hqr : query.reverse.length ≤ w := by simpa using hq
  have hv : ∀ row ∈ rows, query.reverse.length ≤ row.length := by
    intro row hr
    simpa [hw row hr] using hqr
  obtain ⟨n, hn, hr⟩ := callback_eval w rows query.reverse tail (base.stacks 8)
    (base.regs 0) (base.regs 1) (base.regs 2) hqr hv
    (fun row hrow => (hw row hrow).le)
  let next := data false false true false true false [] [] [] (Encoding.encodeList id rows) tail
    ((GreedyScoreEmitProgram.record
      (GreedyDegreeRecordsProgram.countColumn query.length rows)).reverse ++ base.stacks 8)
  have hnext : invariant (Encoding.encodeList id rows) next := invariant_data _ _ _ _ _ _ _ _ _ _
  refine ⟨n, next, ?_, hnext, rfl, ?_⟩
  · simpa only [callbackBudget, List.length_reverse] using hn
  · rw [recordState_eq_data base false true false tail query.reverse _ hi,
      recordState_eq_data next false true false tail [] _ hnext]
    simp only [List.length_reverse] at hr
    exact hr

private theorem unread_false (queries : List (List Bool)) (suffix : List Bool) :
    RecordPrograms.unread (fun _ => false) queries suffix = suffix := by
  induction queries with
  | nil => rfl
  | cons q qs ih => simpa [RecordPrograms.unread] using ih

def scorePrefix (rows : List (List Bool)) (queries : List (List Bool)) : List Bool :=
  (queries.map (fun query => GreedyScoreEmitProgram.record
    (GreedyDegreeRecordsProgram.countColumn query.length rows))).flatten

def scoreWords (rows : List (List Bool)) (queries : List (List Bool)) : List (List Bool) :=
  queries.map (fun query => List.replicate
    (GreedyDegreeRecordsProgram.countColumn query.length rows) false)

private theorem fold_prefix (rows queries : List (List Bool)) (output : List Bool) :
    queries.foldl (fun acc query =>
      (GreedyScoreEmitProgram.record
        (GreedyDegreeRecordsProgram.countColumn query.length rows)).reverse ++ acc) output =
      (scorePrefix rows queries).reverse ++ output := by
  induction queries generalizing output with
  | nil => simp [scorePrefix]
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    simp [scorePrefix, List.reverse_append, List.append_assoc]

/-- Every candidate is processed by the runtime outer loop, in input order. -/
theorem iterate_eval (w : ℕ) (rows queries : List (List Bool)) (suffix output : List Bool)
    (hw : ∀ row ∈ rows, row.length = w) (hq : ∀ q ∈ queries, q.length ≤ w) :
    ∃ n v p c, n ≤ 3 + RecordPrograms.budget (callbackBudget w rows) queries ∧
      Eval iterate n
        (data false false false false false false [] [] [] (Encoding.encodeList id rows)
          (Encoding.encodeList id queries ++ suffix) output)
        (data v p c false true false [] [] [] (Encoding.encodeList id rows) suffix
          ((scorePrefix rows queries).reverse ++ output)) := by
  let base := data false false false false false false [] [] [] (Encoding.encodeList id rows) [] output
  have hb : invariant (Encoding.encodeList id rows) base := invariant_data _ _ _ _ _ _ _ _ _ _
  obtain ⟨n, next, hn, hi, hv, hr⟩ := RecordPrograms.iterate_run_with_on ports callback
    (fun _ => false) (callbackBudget w rows) (invariant (Encoding.encodeList id rows))
    (effect rows) (fun query => query.length ≤ w) (callback_contract w rows hw)
    queries suffix base hq hb false false false
  have hout := RecordPrograms.Visits.fold_of_false hv (by simp)
    (fun d => d.stacks 8) (fun acc query =>
      (GreedyScoreEmitProgram.record
        (GreedyDegreeRecordsProgram.countColumn query.length rows)).reverse ++ acc)
    (fun _ _ _ h => h)
  rw [fold_prefix] at hout
  change next.stacks 8 = (scorePrefix rows queries).reverse ++ output at hout
  rw [recordState_eq_data base false false false _ [] _ hb,
    recordState_eq_data next false true _ _ [] _ hi, hout, unread_false] at hr
  have hany : queries.any (fun _ => false) = false := by simp
  exact ⟨n, next.regs 0, next.regs 1, next.regs 2, hn, by simpa [base, data, iterate, hany] using hr⟩

private theorem zeroValue_eval (v p c tag present found : Bool)
    (family source output : List Bool) :
    Eval (atom (.set 0 false)) 1
      (data v p c tag present found [] [] [] family source output)
      (data false p c tag present found [] [] [] family source output) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 6) (s := 10) 0 false)
    (data v p c tag present found [] [] [] family source output))
  convert h using 1
  apply state_ext
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]
  · rfl

private theorem pushStop_eval (p c tag present found : Bool)
    (family source output : List Bool) :
    Eval (atom (.push 8 0)) 1
      (data false p c tag present found [] [] [] family source output)
      (data false p c tag present found [] [] [] family source (false :: output)) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.push (r := 6) (s := 10) 8 0)
    (data false p c tag present found [] [] [] family source output))
  convert h using 1
  apply state_ext
  · rfl
  · funext i
    fin_cases i <;> simp [data, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr]

private theorem reverseOutput_eval (v p c tag present found : Bool)
    (family source output : List Bool) :
    Eval (.call (StackRoutines.reverseProgram 8 0 9 0 1)) (9 * output.length + 7)
      (data v p c tag present found [] [] [] family source output)
      (data false false c tag present found [] [] [] family source output.reverse) := by
  have h := reverse_eval (data v p c tag present found [] [] [] family source output)
    8 0 9 0 1 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he : afterReverse (data v p c tag present found [] [] [] family source output) 8 0 1 =
      data false false c tag present found [] [] [] family source output.reverse := by
    apply state_ext
    · funext i
      fin_cases i <;> simp [afterReverse, data, readRegs]
    · funext i
      fin_cases i <;> simp [afterReverse, data, StackRoutines.reverseStacks]
  rw [he] at h
  exact h

abbrev finish : Code := .seq (atom (.set 0 false)) (.seq (atom (.push 8 0))
  (.seq (.call (StackRoutines.reverseProgram 8 0 9 0 1)) (atom (.set 2 false))))

private theorem finish_eval (v p c : Bool) (family source output : List Bool) :
    Eval finish (9 * output.length + 19)
      (data v p c false true false [] [] [] family source output)
      (data false false false false true false [] [] [] family source
        (output.reverse ++ [false])) := by
  have h₁ := zeroValue_eval v p c false true false family source output
  have h₂ := pushStop_eval p c false true false family source output
  have h₃ := reverseOutput_eval false p c false true false family source (false :: output)
  have h₄ := setConstant_eval false false c false true false [] [] [] family source
    (false :: output).reverse
  have h := h₁.seq (h₂.seq (h₃.seq h₄))
  have hc : 1 + (1 + ((9 * (false :: output).length + 7) + 1)) =
      9 * output.length + 19 := by simp only [List.length_cons]; omega
  rw [hc] at h
  simpa only [List.reverse_cons] using h

theorem prefix_encoding (rows queries : List (List Bool)) :
    scorePrefix rows queries ++ [false] = Encoding.encodeList id (scoreWords rows queries) := by
  induction queries with
  | nil => rfl
  | cons query queries ih =>
    simpa [scorePrefix, scoreWords, Encoding.encodeList, GreedyScoreEmitProgram.record,
      List.append_assoc] using congrArg
        (fun tail => (GreedyScoreEmitProgram.record
          (GreedyDegreeRecordsProgram.countColumn query.length rows)) ++ tail) ih

abbrev command : Code := .seq iterate finish

/-- A complete finite program produces the exact wire accepted by the native
minimum selector, including the final list terminator and bit order. -/
theorem command_eval (w : ℕ) (rows queries : List (List Bool)) (suffix : List Bool)
    (hw : ∀ row ∈ rows, row.length = w) (hq : ∀ q ∈ queries, q.length ≤ w) :
    ∃ n, n ≤ 22 + RecordPrograms.budget (callbackBudget w rows) queries +
        9 * (scorePrefix rows queries).length ∧
      Eval command n
        (data false false false false false false [] [] [] (Encoding.encodeList id rows)
          (Encoding.encodeList id queries ++ suffix) [])
        (data false false false false true false [] [] [] (Encoding.encodeList id rows) suffix
          (Encoding.encodeList id (scoreWords rows queries))) := by
  obtain ⟨n, v, p, c, hn, hr⟩ := iterate_eval w rows queries suffix [] hw hq
  simp only [List.append_nil] at hr
  have hf := finish_eval v p c (Encoding.encodeList id rows) suffix (scorePrefix rows queries).reverse
  have h := hr.seq hf
  simp only [List.reverse_reverse, prefix_encoding] at h
  refine ⟨_, ?_, h⟩
  simp only [List.length_reverse]
  omega

private theorem count_le_rows (rows : List (List Bool)) (q : ℕ) :
    GreedyDegreeRecordsProgram.countColumn q rows ≤ rows.length := by
  simpa [GreedyDegreeRecordsProgram.countColumn] using
    (List.count_le_length (a := true)
      (l := rows.map (GreedyDegreeRecordsProgram.columnBit q)))

theorem prefix_length_le (rows queries : List (List Bool)) :
    (scorePrefix rows queries).length ≤ queries.length * (2 * rows.length + 2) := by
  induction queries with
  | nil => simp [scorePrefix]
  | cons query queries ih =>
    have hc := count_le_rows rows query.length
    simp only [scorePrefix, List.map_cons, List.flatten_cons, List.length_append,
      GreedyScoreEmitProgram.record, List.length_cons, Encoding.length_frame,
      List.length_replicate, List.length_cons] at ih ⊢
    nlinarith

private theorem payload_length (w : ℕ) (rows : List (List Bool))
    (hw : ∀ row ∈ rows, row.length = w) :
    (rows.map List.length).sum = rows.length * w := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hrow := hw row (by simp)
    have ht := ih (fun r hr => hw r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, hrow, ht]
    ring

theorem family_encoding_length (w : ℕ) (rows : List (List Bool))
    (hw : ∀ row ∈ rows, row.length = w) :
    (Encoding.encodeList id rows).length = 2 * rows.length * w + 2 * rows.length + 1 := by
  rw [show Encoding.encodeList id rows = ProgramEncoding.encodeRecords rows from rfl,
    ProgramEncoding.encodeRecords_length, payload_length w rows hw]
  ring

theorem outer_budget_le (w : ℕ) (rows queries : List (List Bool))
    (hq : ∀ q ∈ queries, q.length ≤ w) :
    RecordPrograms.budget (callbackBudget w rows) queries ≤ queries.length *
      (7 * (Encoding.encodeList id rows).length + rows.length * (21 * w + 29) + 8 * w + 28) := by
  induction queries with
  | nil => simp [RecordPrograms.budget]
  | cons query queries ih =>
    have hquery := hq query (by simp)
    have ht := ih (fun q h => hq q (by simp [h]))
    simp only [RecordPrograms.budget, callbackBudget, List.length_cons]
    nlinarith

abbrev program := StructuredCalls.compiled command 7 8

/-- Uniform bit-operation bound for every score table. No loop is unrolled
using the number of candidates, rows, or coordinates. -/
theorem program_runs (w : ℕ) (rows queries : List (List Bool)) (suffix : List Bool)
    (hw : ∀ row ∈ rows, row.length = w) (hq : ∀ q ∈ queries, q.length ≤ w) :
    BitProgram.RunsIn program
      (23 + queries.length * (rows.length * (35 * w + 61) + 8 * w + 53))
      ((data false false false false false false [] [] [] (Encoding.encodeList id rows)
        (Encoding.encodeList id queries ++ suffix) []).withPC (some program.entry))
      ((data false false false false true false [] [] [] (Encoding.encodeList id rows) suffix
        (Encoding.encodeList id (scoreWords rows queries))).withPC none) := by
  obtain ⟨n, hn, hr⟩ := command_eval w rows queries suffix hw hq
  have hb := outer_budget_le w rows queries hq
  rw [family_encoding_length w rows hw] at hb
  have hp := prefix_length_le rows queries
  refine ⟨n + 1, ?_, StructuredCalls.compiled_halt_trace hr 7 8⟩
  nlinarith

/-- The table producer also executes on the existing primitive tape machine.
The compiler multiplier is a constant of this one fixed program. -/
theorem primitive_runs (w : ℕ) (rows queries : List (List Bool)) (suffix : List Bool)
    (hw : ∀ row ∈ rows, row.length = w) (hq : ∀ q ∈ queries, q.length ≤ w) :
    Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program *
        (23 + queries.length * (rows.length * (35 * w + 61) + 8 * w + 53)))
      (BitProgram.primitiveCfg program
        ((data false false false false false false [] [] [] (Encoding.encodeList id rows)
          (Encoding.encodeList id queries ++ suffix) []).withPC (some program.entry)))
      (BitProgram.primitiveCfg program
        ((data false false false false true false [] [] [] (Encoding.encodeList id rows) suffix
          (Encoding.encodeList id (scoreWords rows queries))).withPC none)) :=
  BitProgram.primitive_execution program (program_runs w rows queries suffix hw hq)

def queryWords {width : ℕ} (candidates : List (Fin width)) : List (List Bool) :=
  candidates.map (fun q => List.replicate q.val false)

theorem scoreWords_degrees {width : ℕ} (members : List (Finset (Fin width)))
    (hn : members.Nodup) (candidates : List (Fin width)) :
    scoreWords (members.map GreedyColumnSemantics.incidenceRow) (queryWords candidates) =
      candidates.map (fun q => List.replicate (GreedyContainers.degree members.toFinset q) false) := by
  simp only [scoreWords, queryWords, List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_def, List.length_replicate]
  congr 1
  exact GreedyColumnSemantics.count_read_rows members hn q

/-- The produced words are the native greedy degrees of the actual listed
family, rather than scores supplied as an oracle to the minimum selector. -/
theorem program_degrees_runs {width : ℕ} (members : List (Finset (Fin width)))
    (hn : members.Nodup) (candidates : List (Fin width)) (suffix : List Bool) :
    BitProgram.RunsIn program
      (23 + candidates.length * (members.length * (35 * width + 61) + 8 * width + 53))
      ((data false false false false false false [] [] []
        (Encoding.encodeList id (members.map GreedyColumnSemantics.incidenceRow))
        (Encoding.encodeList id (queryWords candidates) ++ suffix) []).withPC (some program.entry))
      ((data false false false false true false [] [] []
        (Encoding.encodeList id (members.map GreedyColumnSemantics.incidenceRow)) suffix
        (Encoding.encodeList id
          (candidates.map (fun q => List.replicate
            (GreedyContainers.degree members.toFinset q) false)))).withPC none) := by
  have hw := GreedyColumnSemantics.incidenceRows_width members
  have hq : ∀ q ∈ queryWords candidates, q.length ≤ width := by
    intro query hquery
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hquery
    simp only [List.length_replicate]
    exact q.isLt.le
  have h := program_runs width (members.map GreedyColumnSemantics.incidenceRow)
    (queryWords candidates) suffix hw hq
  rw [scoreWords_degrees members hn candidates] at h
  simpa only [queryWords, List.length_map] using h

end Sudoku.GreedyDegreeTableProgram

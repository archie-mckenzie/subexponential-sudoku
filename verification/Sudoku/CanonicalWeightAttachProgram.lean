import Sudoku.CanonicalRecordCountProgram
import Sudoku.CanonicalWeightCounterProgram
import Sudoku.CanonicalAttachOrder
import Sudoku.DPRecordEmitProgram
import Sudoku.CanonicalFrameCall
import OAI.Algorithms.SubexponentialSAT.SubexpScanPrimitives
import OAI.Algorithms.SubexponentialSAT.Subexp.SelectorProgram

/-!
# Physical canonical weights for the static candidate table

The sole input is a framed list of edge masks in descending global rank.
A paid preserving pass counts its records. The second pass decrements the
remaining counter, builds each binary weight from the remaining/visited
counter lengths, and emits a weight frame followed by an edge frame onto
the output. Prepending these pairs reverses the descending input order.
No one-hot mask or numeric weight is part of the machine's input.
-/

namespace Sudoku.CanonicalWeightAttachProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives

abbrev Data := State 3 10
abbrev Code := Cmd 3 10
abbrev data := CanonicalRecordCountProgram.data
abbrev unary (n : ℕ) : List Bool := List.replicate n true
abbrev atom (a : StructuredProgram.Atom 3 10) : Code := .base (.atom a)

def ports : RecordPrograms.Ports 3 10 where
  tag := 0
  present := 1
  found := 2
  source := 0
  payload := 2
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

abbrev weightPorts : Fin 5 → Fin 10 := ![3, 4, 5, 7, 8]
abbrev weightFramePorts : Fin 4 → Fin 10 := ![0, 5, 6, 9]
abbrev edgeFramePorts : Fin 4 → Fin 10 := ![0, 1, 6, 9]

abbrev makeWeight : Code := CanonicalWeightCounterProgram.command weightPorts 0 1
abbrev restoreEdge : Code := RecoveryProgramStack.transfer 2 1 0 1
abbrev emitWeight : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram id weightFramePorts)
abbrev emitEdge : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram id edgeFramePorts)
abbrev advance : Code := .seq (atom (.push 4 0)) (atom (.set 0 false))
abbrev callback : Code := .seq (atom (.pop 3 0 1))
  (.seq makeWeight (.seq restoreEdge (.seq emitWeight (.seq emitEdge advance))))
abbrev attach : Code := RecordPrograms.iterate ports callback
abbrev command : Code := .seq CanonicalRecordCountProgram.command
  (.seq attach (CallWorkspace.clearOne 4 0 1))

private theorem record_state (v p f v' p' f' : Bool)
    (src edge payload remaining visited weight output work tmp scratch src' payload' : List Bool) :
    RecordPrograms.state ports (data v p f src edge payload remaining visited weight
      output work tmp scratch) v' p' f' src' payload' =
      data v' p' f' src' edge payload' remaining visited weight output work tmp scratch := by
  apply state_ext
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data, CanonicalRecordCountProgram.data]
  · funext i
    fin_cases i <;> simp [RecordPrograms.state, ports, data, CanonicalRecordCountProgram.data]

private theorem popRemaining_eval (src edge out : List Bool) (i j : ℕ) (f : Bool) :
    Eval (atom (.pop 3 0 1)) 1
      (data false true f src [] edge.reverse (unary (i + 1)) (unary j) [] out [] [] [])
      (data true true f src [] edge.reverse (unary i) (unary j) [] out [] [] []) := by
  have h := Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.pop (r := 3) (s := 10) 3 0 1)
    (data false true f src [] edge.reverse (unary (i + 1)) (unary j) [] out [] [] []))
  convert h using 1
  apply state_ext
  · funext k
    fin_cases k <;> simp [data, CanonicalRecordCountProgram.data, unary,
      List.replicate_succ, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs]
  · funext k
    fin_cases k <;> simp [data, CanonicalRecordCountProgram.data, unary,
      List.replicate_succ, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

private theorem makeWeight_eval (src edge out : List Bool) (i j : ℕ) (f : Bool) :
    Eval makeWeight (11 * (i + j) + 20)
      (data true true f src [] edge.reverse (unary i) (unary j) [] out [] [] [])
      (data false false f src [] edge.reverse (unary i) (unary j)
        (CanonicalWeightCounterProgram.word i j) out [] [] []) := by
  let a := data true true f src [] edge.reverse (unary i) (unary j) [] out [] [] []
  have h := CanonicalWeightCounterProgram.eval weightPorts (by decide) 0 1
    (by decide) a rfl rfl
  have he : CanonicalWeightCounterProgram.final weightPorts 0 1 a =
      data false false f src [] edge.reverse (unary i) (unary j)
        (CanonicalWeightCounterProgram.word i j) out [] [] [] := by
    apply state_ext
    · funext k
      fin_cases k <;> simp [CanonicalWeightCounterProgram.final, a, data,
        CanonicalRecordCountProgram.data, readRegs]
    · funext k
      fin_cases k <;> simp [CanonicalWeightCounterProgram.final, a, data,
        CanonicalRecordCountProgram.data, unary, weightPorts]
  rw [he] at h
  simpa [CanonicalWeightCounterProgram.time, a, data, CanonicalRecordCountProgram.data,
    weightPorts, unary] using h

private theorem restoreEdge_eval (src edge weight out : List Bool) (i j : ℕ) (f : Bool) :
    Eval restoreEdge (3 * edge.length + 3)
      (data false false f src [] edge.reverse (unary i) (unary j) weight out [] [] [])
      (data false false f src edge [] (unary i) (unary j) weight out [] [] []) := by
  let a := data false false f src [] edge.reverse (unary i) (unary j) weight out [] [] []
  have h := RecoveryProgramStack.transfer_eval (2 : Fin 10) 1 (0 : Fin 3) 1
    (by decide) (by decide) a
  have he : RecoveryProgramStack.transferState 2 1 0 1 a =
      data false false f src edge [] (unary i) (unary j) weight out [] [] [] := by
    apply state_ext
    · funext k
      fin_cases k <;> simp [RecoveryProgramStack.transferState, a, data,
        CanonicalRecordCountProgram.data, readRegs]
    · funext k
      fin_cases k <;> simp [RecoveryProgramStack.transferState, StackRoutines.transferStacks,
        a, data, CanonicalRecordCountProgram.data]
  rw [he] at h
  simpa [a, data, CanonicalRecordCountProgram.data] using h

private theorem emitWeight_eval (src edge weight out : List Bool) (i j : ℕ) (f : Bool) :
    Eval emitWeight (8 * weight.length + 12)
      (data false false f src edge [] (unary i) (unary j) weight out [] [] [])
      (data true true f src edge [] (unary i) (unary j) []
        (Encoding.frame weight ++ out) [] [] []) := by
  let d := data false false f src edge [] (unary i) (unary j) weight out [] [] []
  have h : Eval emitWeight (8 * weight.length + 12) d
      (CanonicalFrameCall.result id weightFramePorts d) :=
    CanonicalFrameCall.eval id weightFramePorts Function.injective_id (by decide) d rfl
  have he : CanonicalFrameCall.result id weightFramePorts d =
      data true true f src edge [] (unary i) (unary j) []
        (Encoding.frame weight ++ out) [] [] [] := by
    apply state_ext
    · funext k
      fin_cases k <;> simp [CanonicalFrameCall.result, d, data,
        CanonicalRecordCountProgram.data, readRegs]
    · funext k
      fin_cases k <;> simp [CanonicalFrameCall.result, d, data,
        CanonicalRecordCountProgram.data, weightFramePorts]
  rw [he] at h
  exact h

private theorem emitEdge_eval (src edge out : List Bool) (i j : ℕ) (f : Bool) :
    Eval emitEdge (8 * edge.length + 12)
      (data true true f src edge [] (unary i) (unary j) [] out [] [] [])
      (data true true f src [] [] (unary i) (unary j) []
        (Encoding.frame edge ++ out) [] [] []) := by
  let d := data true true f src edge [] (unary i) (unary j) [] out [] [] []
  have h : Eval emitEdge (8 * edge.length + 12) d
      (CanonicalFrameCall.result id edgeFramePorts d) :=
    CanonicalFrameCall.eval id edgeFramePorts Function.injective_id (by decide) d rfl
  have he : CanonicalFrameCall.result id edgeFramePorts d =
      data true true f src [] [] (unary i) (unary j) []
        (Encoding.frame edge ++ out) [] [] [] := by
    apply state_ext
    · funext k
      fin_cases k <;> simp [CanonicalFrameCall.result, d, data,
        CanonicalRecordCountProgram.data, readRegs]
    · funext k
      fin_cases k <;> simp [CanonicalFrameCall.result, d, data,
        CanonicalRecordCountProgram.data, edgeFramePorts]
  rw [he] at h
  exact h

private theorem advance_eval (src out : List Bool) (i j : ℕ) (f : Bool) :
    Eval advance 2 (data true true f src [] [] (unary i) (unary j) [] out [] [] [])
      (data false true f src [] [] (unary i) (unary (j + 1)) [] out [] [] []) := by
  let a := data true true f src [] [] (unary i) (unary j) [] out [] [] []
  have h := (Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.push (r := 3) (s := 10) 4 0) a)).seq
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.set 0 false) _))
  convert h using 1
  apply state_ext
  · funext k
    fin_cases k <;> simp [a, data, CanonicalRecordCountProgram.data,
      StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  · funext k
    fin_cases k <;> simp [a, data, CanonicalRecordCountProgram.data, unary,
      List.replicate_succ, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

/-- Actual construction and serialization of one canonical binary weight. -/
theorem callback_eval (src edge out : List Bool) (i j : ℕ) (f : Bool) :
    Eval callback (11 * edge.length + 19 * (i + j) + 66)
      (data false true f src [] edge.reverse (unary (i + 1)) (unary j) [] out [] [] [])
      (data false true f src [] [] (unary i) (unary (j + 1)) []
        (Encoding.frame edge ++ Encoding.frame (CanonicalWeightCounterProgram.word i j) ++ out)
        [] [] []) := by
  have h := (popRemaining_eval src edge out i j f).seq
    ((makeWeight_eval src edge out i j f).seq
      ((restoreEdge_eval src edge (CanonicalWeightCounterProgram.word i j) out i j f).seq
        ((emitWeight_eval src edge (CanonicalWeightCounterProgram.word i j) out i j f).seq
          ((emitEdge_eval src edge
            (Encoding.frame (CanonicalWeightCounterProgram.word i j) ++ out) i j f).seq
            (advance_eval src (Encoding.frame edge ++
              (Encoding.frame (CanonicalWeightCounterProgram.word i j) ++ out)) i j f)))))
  convert h using 1 <;>
    (try simp [CanonicalWeightCounterProgram.word, List.append_assoc]) <;> omega

abbrev sumWidth (rows : List (List Bool)) : ℕ := (rows.map List.length).sum

def base (rows : List (List Bool)) (j : ℕ) (out : List Bool) : Data :=
  data false true false [] [] [] (unary rows.length) (unary j) [] out [] [] []

def loopTime : List (List Bool) → ℕ → ℕ
  | [], _ => 1
  | edge :: rows, j =>
    (6 * edge.length + 4 + (11 * edge.length + 19 * (rows.length + j) + 66 + 2)) +
      loopTime rows (j + 1) + 1

/-- Every row is parsed and processed by the same fixed callback. -/
theorem loop_eval (rows : List (List Bool)) (j : ℕ) (out : List Bool) :
    Eval (RecordPrograms.loop ports callback) (loopTime rows j)
      (RecordPrograms.afterTag ports (base rows j out) rows [])
      (data false true false [] [] [] [] (unary (j + rows.length)) []
        (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows j) ++ out)
        [] [] []) := by
  induction rows generalizing j out with
  | nil =>
    change Eval (.while ports.tag (RecordPrograms.body ports callback)) 1
      (RecordPrograms.state ports
        (data false true false [] [] [] [] (unary j) [] out [] [] [])
        false true false [] [])
      (data false true false [] [] [] [] (unary j) [] out [] [] [])
    rw [record_state]
    exact Eval.while_false rfl
  | cons edge rows ih =>
    let tail := Encoding.encodeList id rows
    let nextOut := Encoding.frame edge ++
      Encoding.frame (CanonicalWeightCounterProgram.word rows.length j) ++ out
    have hr := RecordPrograms.reader_eval ports (base (edge :: rows) j out)
      edge tail [] true true false
    have hc := callback_eval tail edge out rows.length j false
    have hreader : Eval (RecordPrograms.reader ports) (6 * edge.length + 4)
        (RecordPrograms.afterTag ports (base (edge :: rows) j out) (edge :: rows) [])
        (data false true false tail [] edge.reverse (unary (rows.length + 1))
          (unary j) [] out [] [] []) := by
      simpa [RecordPrograms.afterTag, base, record_state, tail] using hr
    have hp := RecordPrograms.pop_list_eval ports (base rows (j + 1) nextOut)
      rows [] false true
    have hbranch : Eval
        (.ite ports.found (RecordPrograms.atom (.set ports.tag false))
          (RecordPrograms.atom (.pop ports.source ports.tag ports.present))) 2
        (data false true false tail [] [] (unary rows.length) (unary (j + 1)) [] nextOut [] [] [])
        (RecordPrograms.afterTag ports (base rows (j + 1) nextOut) rows []) := by
      apply Eval.ite_false rfl
      simpa [base, record_state, tail] using hp
    have hbody := hreader.seq (hc.seq hbranch)
    have hg : (RecordPrograms.afterTag ports (base (edge :: rows) j out)
        (edge :: rows) []).regs ports.tag = true := by
      simp [RecordPrograms.afterTag]
    have hrun := Eval.while_true hg hbody (ih (j + 1) nextOut)
    have hj : j + 1 + rows.length = j + (edge :: rows).length := by
      simp only [List.length_cons]
      omega
    have hout : Subexp.SelectorProgram.rawRecords
        (CanonicalAttachOrder.pairs rows (j + 1)) ++ nextOut =
        Subexp.SelectorProgram.rawRecords
          (CanonicalAttachOrder.pairs (edge :: rows) j) ++ out := by
      rw [CanonicalAttachOrder.rawRecords_cons]
      simp only [nextOut, List.append_assoc]
    rw [hj, hout] at hrun
    exact hrun

theorem loopTime_eq (rows : List (List Bool)) (j : ℕ) :
    loopTime rows j = 17 * sumWidth rows + (19 * (rows.length + j) + 54) * rows.length + 1 := by
  induction rows generalizing j with
  | nil => simp [loopTime, sumWidth]
  | cons edge rows ih =>
    simp only [loopTime, sumWidth, List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- The scan starts from the framed wire, including its leading list tag. -/
theorem attach_eval (rows : List (List Bool)) (j : ℕ) (out : List Bool)
    (v p f : Bool) :
    Eval attach (17 * sumWidth rows + (19 * (rows.length + j) + 54) * rows.length + 3)
      (data v p f (Encoding.encodeList id rows) [] [] (unary rows.length)
        (unary j) [] out [] [] [])
      (data false true false [] [] [] [] (unary (j + rows.length)) []
        (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows j) ++ out)
        [] [] []) := by
  have hs := RecordPrograms.set_found_eval ports (base rows j out) v p f false
    (Encoding.encodeList id rows) []
  have hp := RecordPrograms.pop_list_eval ports (base rows j out) rows [] v p
  simp only [List.append_nil] at hp
  have hl := loop_eval rows j out
  have h := hs.seq (hp.seq hl)
  rw [loopTime_eq] at h
  convert h using 1 <;> (try simp [base, record_state, Nat.add_assoc]) <;> omega

/-- Full source budget, including the initial record-count pass and cleanup. -/
def budget (rows : List (List Bool)) : ℕ :=
  7 * (Encoding.encodeList id rows).length + 25 * sumWidth rows +
    19 * rows.length ^ 2 + 70 * rows.length + 14

theorem budget_eq (rows : List (List Bool)) :
    budget rows = 19 * rows.length ^ 2 + 39 * sumWidth rows + 84 * rows.length + 21 := by
  have hlen := ProgramEncoding.encodeRecords_length rows
  change (Encoding.encodeList id rows).length = 2 * sumWidth rows + 2 * rows.length + 1 at hlen
  unfold budget
  rw [hlen]
  ring

theorem sumWidth_le (rows : List (List Bool)) (w : ℕ)
    (hw : ∀ row ∈ rows, row.length ≤ w) : sumWidth rows ≤ rows.length * w := by
  induction rows with
  | nil => simp [sumWidth]
  | cons row rows ih =>
    have hh := hw row (by simp)
    have ht := ih (fun item hi => hw item (by simp [hi]))
    simp only [sumWidth, List.map_cons, List.sum_cons, List.length_cons] at *
    nlinarith

theorem budget_le_width (rows : List (List Bool)) (w : ℕ)
    (hw : ∀ row ∈ rows, row.length ≤ w) :
    budget rows + 1 ≤ 19 * rows.length ^ 2 + 39 * rows.length * w + 84 * rows.length + 22 := by
  rw [budget_eq]
  have hs := sumWidth_le rows w hw
  nlinarith

/-- The materialized DP input also has polynomial bit length. -/
theorem output_length (rows : List (List Bool)) (j : ℕ) :
    (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows j)).length =
      2 * sumWidth rows + (2 * (rows.length + j) + 4) * rows.length := by
  induction rows generalizing j with
  | nil => simp [CanonicalAttachOrder.pairs, Subexp.SelectorProgram.rawRecords, sumWidth]
  | cons edge rows ih =>
    rw [CanonicalAttachOrder.rawRecords_cons]
    simp only [List.length_append, Encoding.length_frame, ih,
      CanonicalWeightCounterProgram.word, List.length_replicate, List.length_cons,
      List.length_singleton, List.length_nil, sumWidth, List.map_cons, List.sum_cons]
    ring

/-- A single input wire determines all weights. No advice counters are supplied. -/
theorem command_eval (rows : List (List Bool)) (v p f : Bool) :
    ∃ n, n ≤ budget rows ∧ Eval command n
      (data v p f (Encoding.encodeList id rows) [] [] [] [] [] [] [] [] [])
      (data false false false [] [] [] [] [] []
        (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows 0)) [] [] []) := by
  obtain ⟨n, hn, hc⟩ := CanonicalRecordCountProgram.command_eval rows
    [] [] [] [] [] [] v p f
  have ha := attach_eval rows 0 [] false true false
  simp only [List.append_nil] at hc
  simp only [Nat.zero_add, Nat.add_zero, List.append_nil] at ha
  let out := Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows 0)
  let a := data false true false [] [] [] [] (unary rows.length) [] out [] [] []
  have hclear := CallWorkspace.clearOne_eval (4 : Fin 10) (0 : Fin 3) 1 a
  have he : CallWorkspace.clearedOne 4 0 1 a =
      data false false false [] [] [] [] [] [] out [] [] [] := by
    apply state_ext
    · funext k
      fin_cases k <;> simp [CallWorkspace.clearedOne, a, data,
        CanonicalRecordCountProgram.data, readRegs]
    · funext k
      fin_cases k <;> simp [CallWorkspace.clearedOne, StackRoutines.clearStacks,
        a, data, CanonicalRecordCountProgram.data]
  rw [he] at hclear
  have hlen : (a.stacks 4).length = rows.length := by
    simp [a, data, CanonicalRecordCountProgram.data, unary]
  rw [hlen] at hclear
  have h := hc.seq (ha.seq hclear)
  refine ⟨n + (17 * sumWidth rows + (19 * rows.length + 54) * rows.length + 3 +
    (2 * rows.length + 3)), ?_, ?_⟩
  · unfold budget
    change n ≤ 7 * (Encoding.encodeList id rows).length + 8 * sumWidth rows +
      14 * rows.length + 8 at hn
    nlinarith [hn]
  · simpa [command, a, out, unary, List.append_nil] using h

/-- A fixed polynomial in the actual serialized input length. -/
theorem budget_le_wire (rows : List (List Bool)) :
    budget rows + 1 ≤ 128 * ((Encoding.encodeList id rows).length + 1) ^ 2 := by
  have hlen := ProgramEncoding.encodeRecords_length rows
  change (Encoding.encodeList id rows).length = 2 * sumWidth rows + 2 * rows.length + 1 at hlen
  have hr : rows.length ≤ (Encoding.encodeList id rows).length := by omega
  have hs : sumWidth rows ≤ (Encoding.encodeList id rows).length := by omega
  unfold budget
  have hsq := Nat.pow_le_pow_left hr 2
  nlinarith

abbrev program := compiled command (0 : Fin 10) 6

def final (rows : List (List Bool)) : Data :=
  data false false false [] [] [] [] [] []
    (Subexp.SelectorProgram.rawRecords (CanonicalAttachOrder.pairs rows 0)) [] [] []

theorem initial_eq (rows : List (List Bool)) :
    initial program (Encoding.encodeList id rows) =
      (data false false false (Encoding.encodeList id rows) [] [] [] [] [] [] [] [] []).withPC
        (some program.entry) := by
  unfold initial StructuredProgram.State.withPC
  congr 1
  · funext k; fin_cases k <;> rfl
  · funext k; fin_cases k <;> rfl

/-- Arbitrary incoming registers are accepted and normalized by the program. -/
theorem program_trace (rows : List (List Bool)) (v p f : Bool) :
    ∃ n, n ≤ budget rows + 1 ∧ Trace program n
      ((data v p f (Encoding.encodeList id rows) [] [] [] [] [] [] [] [] []).withPC
        (some program.entry)) ((final rows).withPC none) := by
  obtain ⟨n, hn, hr⟩ := command_eval rows v p f
  exact ⟨n + 1, by omega, compiled_halt_trace hr 0 6⟩

/-- Fixed port relocation preserves all caller state outside the ten local stacks. -/
theorem lifted_call {R S : ℕ} (reg : Fin 3 → Fin R) (stk : Fin 10 → Fin S)
    (frame : State R S) (hreg : Function.Injective reg) (hstk : Function.Injective stk)
    (rows : List (List Bool)) (v p f : Bool) :
    ∃ n, n ≤ budget rows + 1 ∧
      Eval (.call (ProgramLinking.liftProgram program reg stk)) n
        (embedState reg stk frame
          (data v p f (Encoding.encodeList id rows) [] [] [] [] [] [] [] [] []))
        (embedState reg stk frame (final rows)) := by
  obtain ⟨n, hn, hr⟩ := program_trace rows v p f
  exact ⟨n, hn, eval_call_lifted program reg stk frame hreg hstk hr⟩

/-- A real finite-program execution, with every frame bit and arithmetic bit paid. -/
theorem program_runs (rows : List (List Bool)) :
    RunsIn program (budget rows + 1) (initial program (Encoding.encodeList id rows))
      ((final rows).withPC none) := by
  obtain ⟨n, hn, hr⟩ := command_eval rows false false false
  rw [initial_eq]
  exact ⟨n + 1, by omega, compiled_halt_trace hr 0 6⟩

theorem primitive_runs (rows : List (List Bool)) :
    Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (128 * ((Encoding.encodeList id rows).length + 1) ^ 2))
      ((primitive program).init (Encoding.encodeList id rows))
      (primitiveCfg program ((final rows).withPC none)) := by
  have h := primitive_execution program ((program_runs rows).mono (budget_le_wire rows))
  simpa only [primitive_initial] using h

/-- The exact DP wire, now generated from edge masks alone in global rank order. -/
theorem canonical_output {m : ℕ} (edge : Fin m → List Bool) :
    (final (List.ofFn edge).reverse).stacks 6 =
      Subexp.SelectorProgram.rawRecords
        (List.ofFn (fun i => (edge i, CanonicalWeightBits.word i))) := by
  change Subexp.SelectorProgram.rawRecords
    (CanonicalAttachOrder.pairs (List.ofFn edge).reverse 0) = _
  rw [CanonicalAttachOrder.pairs_canonical]

end Sudoku.CanonicalWeightAttachProgram

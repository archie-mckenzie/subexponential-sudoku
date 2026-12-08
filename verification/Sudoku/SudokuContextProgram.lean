import Sudoku.DPRecordEmitProgram
import Sudoku.FramedWordParser

/-!
A fixed native serializer for the immutable three-field decision context and
its enclosing recovery input. Every copied bit and escape-frame bit is paid.
Inputs are preserved; the only output changes are the context and whole input.
-/

namespace Sudoku.SudokuContextProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 3 9
abbrev Code := Cmd 3 9

private theorem state_ext {a b : Data} (hr : a.regs = b.regs) (hs : a.stacks = b.stacks) :
    a = b := by
  cases a
  cases b
  cases hr
  cases hs
  rfl

private theorem eval_start_eq {cmd : Code} {steps : ℕ} {a b e : Data}
    (h : a = b) (he : Eval cmd steps b e) : Eval cmd steps a e := by
  cases h
  exact he

def field (i : Fin 5) : Fin 9 := ⟨i.val, by omega⟩
def destination (last : Bool) : Fin 9 := if last then 8 else 4

def framePorts (last : Bool) : Fin 4 → Fin 9 := ![6, 5, destination last, 7]

theorem framePorts_injective (last : Bool) : Function.Injective (framePorts last) := by
  cases last <;> decide

abbrev copy (src dst : Fin 9) : Code :=
  .call (StackRoutines.copyProgram src dst 6 0 1)

def copied (src dst : Fin 9) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩

theorem copy_eval (src dst : Fin 9) (d : Data)
    (hsd : src ≠ dst) (hs6 : src ≠ 6) (h6d : (6 : Fin 9) ≠ dst)
    (h6 : d.stacks 6 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) :=
  .call _ (ListRegisterProgram.copy_run src dst 6 0 1 hsd hs6 h6d (by decide)
    d.regs d.stacks h6)

abbrev prependFrame (src : Fin 5) (last : Bool) : Code :=
  .seq (copy (field src) 5)
    (.call (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram id (framePorts last)))

/-- One preserving copy followed by one genuine frame-emitter call. -/
theorem prependFrame_eval (src : Fin 5) (last : Bool) (d : Data)
    (h5 : d.stacks 5 = []) (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) :
    ∃ e : Data, Eval (prependFrame src last) (15 * (d.stacks (field src)).length + 17) d e ∧
      e.stacks = Function.update d.stacks (destination last)
        (Encoding.frame (d.stacks (field src)) ++ d.stacks (destination last)) := by
  have hs5 : field src ≠ 5 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [field] at hv
    have := src.isLt
    omega
  have hs6 : field src ≠ 6 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [field] at hv
    have := src.isLt
    omega
  let c := copied (field src) 5 d
  have hc := copy_eval (field src) 5 d hs5 hs6 (by decide) h6
  have hc5 : c.stacks 5 = d.stacks (field src) := by
    simp [c, copied, StackRoutines.copyStacks, h5]
  have hc7 : c.stacks 7 = [] := by
    simp [c, copied, StackRoutines.copyStacks, h7]
  obtain ⟨e, he, hs, _⟩ := DPRecordEmitProgram.emitFrame_lifted_eval id (framePorts last)
    Function.injective_id (framePorts_injective last) c hc7
  change Eval (.call (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram id (framePorts last)))
    (8 * (c.stacks 5).length + 12) c e at he
  rw [hc5] at he
  refine ⟨e, ?_, ?_⟩
  · convert hc.seq he using 1 <;> first | rfl | omega
  · rw [hs]
    funext i
    cases last <;> fin_cases i <;>
      simp [framePorts, destination, c, copied, StackRoutines.copyStacks, h5]

theorem frame_eq_wire (word : List Bool) : Encoding.frame word = FramedWordParser.wire word := by
  induction word with
  | nil => rfl
  | cons bit word ih => simp only [Encoding.frame_cons, FramedWordParser.wire, ih]

/-- The agreed immutable context order. -/
def context (universeWord masks pairs : List Bool) : List Bool :=
  Encoding.frame universeWord ++ Encoding.frame masks ++ Encoding.frame pairs

def recoveryInput (universeWord masks pairs compatible : List Bool) : List Bool :=
  Encoding.frame (context universeWord masks pairs) ++ compatible

def command : Code :=
  .seq (prependFrame 2 false)
    (.seq (prependFrame 1 false)
      (.seq (prependFrame 0 false)
        (.seq (copy 3 8) (prependFrame 4 true))))

def program := compiled command 0 8

def cost (universeWord masks pairs compatible : List Bool) : ℕ :=
  45 * (universeWord.length + masks.length + pairs.length) + 7 * compatible.length + 118

def data (r : Fin 3 → Bool) (universeWord masks pairs compatible ctx out : List Bool) : Data :=
  ⟨r, ![universeWord, masks, pairs, compatible, ctx, [], [], [], out]⟩

private theorem frame_data (src : Fin 5) (last : Bool) (r : Fin 3 → Bool)
    (universeWord masks pairs compatible ctx out : List Bool) :
    ∃ e : Data, Eval (prependFrame src last)
      (15 * ((data r universeWord masks pairs compatible ctx out).stacks (field src)).length + 17)
      (data r universeWord masks pairs compatible ctx out) e ∧
      e = data e.regs universeWord masks pairs compatible
        (if last then ctx else
          Encoding.frame ((data r universeWord masks pairs compatible ctx out).stacks (field src)) ++ ctx)
        (if last then
          Encoding.frame ((data r universeWord masks pairs compatible ctx out).stacks (field src)) ++ out else out) := by
  obtain ⟨e, he, hs⟩ := prependFrame_eval src last
    (data r universeWord masks pairs compatible ctx out) rfl rfl rfl
  refine ⟨e, he, ?_⟩
  apply state_ext
  · rfl
  · rw [hs]
    funext i
    cases last <;> fin_cases i <;> simp [data, destination]

/-- Full serialization starts with only the four physical input fields. -/
theorem command_eval (r : Fin 3 → Bool) (universeWord masks pairs compatible : List Bool) :
    ∃ e : Data, Eval command (cost universeWord masks pairs compatible)
      (data r universeWord masks pairs compatible [] []) e ∧
      e = data e.regs universeWord masks pairs compatible (context universeWord masks pairs)
        (recoveryInput universeWord masks pairs compatible) := by
  obtain ⟨a, ha, hsa⟩ := frame_data 2 false r universeWord masks pairs compatible [] []
  change Eval (prependFrame 2 false) (15 * pairs.length + 17)
    (data r universeWord masks pairs compatible [] []) a at ha
  have hsa' : a = data a.regs universeWord masks pairs compatible (Encoding.frame pairs) [] := by
    simpa [data, field] using hsa
  obtain ⟨b, hb, hsb⟩ := frame_data 1 false a.regs universeWord masks pairs compatible
    (Encoding.frame pairs) []
  have hb' : Eval (prependFrame 1 false) (15 * masks.length + 17) a b := by
    exact eval_start_eq hsa' hb
  have hsb' : b = data b.regs universeWord masks pairs compatible
      (Encoding.frame masks ++ Encoding.frame pairs) [] := by
    simpa [data, field] using hsb
  obtain ⟨c, hc, hsc⟩ := frame_data 0 false b.regs universeWord masks pairs compatible
    (Encoding.frame masks ++ Encoding.frame pairs) []
  have hc' : Eval (prependFrame 0 false) (15 * universeWord.length + 17) b c := by
    exact eval_start_eq hsb' hc
  have hsc' : c = data c.regs universeWord masks pairs compatible (context universeWord masks pairs) [] := by
    simpa [data, field, context] using hsc
  let d := copied 3 8 c
  have hd := copy_eval 3 8 c (by decide) (by decide) (by decide)
    (by rw [hsc']; rfl)
  have hc3 : c.stacks 3 = compatible := by
    have h := congrArg (fun state : Data => state.stacks 3) hsc'
    change c.stacks 3 = compatible at h
    exact h
  have hd' : Eval (copy 3 8) (7 * compatible.length + 5) c d := by
    simpa only [hc3] using hd
  have hds : d = data d.regs universeWord masks pairs compatible (context universeWord masks pairs) compatible := by
    apply state_ext
    · rfl
    · funext i
      rw [show d.stacks = StackRoutines.copyStacks 3 8 c.stacks by rfl, hsc']
      fin_cases i <;> simp [data, StackRoutines.copyStacks, context]
  obtain ⟨e, he, hse⟩ := frame_data 4 true d.regs universeWord masks pairs compatible
    (context universeWord masks pairs) compatible
  have he' : Eval (prependFrame 4 true)
      (15 * (context universeWord masks pairs).length + 17) d e := by
    exact eval_start_eq hds he
  have ht := ha.seq (hb'.seq (hc'.seq (hd'.seq he')))
  refine ⟨e, ?_, ?_⟩
  · convert ht using 1 <;>
      simp [command, cost, context, Encoding.length_frame] <;> omega
  · simpa [recoveryInput, data, field] using hse

/-- Primitive-machine execution uses a fixed compiler coefficient. -/
theorem primitive_run (r : Fin 3 → Bool) (universeWord masks pairs compatible : List Bool) :
    ∃ e : Data, Computation.RunsIn (primitive program).step
      (primitiveOverhead program * (cost universeWord masks pairs compatible + 1))
      (primitiveCfg program
        ((data r universeWord masks pairs compatible [] []).withPC (some program.entry)))
      (primitiveCfg program (e.withPC none)) ∧
      e = data e.regs universeWord masks pairs compatible (context universeWord masks pairs)
        (recoveryInput universeWord masks pairs compatible) := by
  obtain ⟨e, he, hs⟩ := command_eval r universeWord masks pairs compatible
  exact ⟨e, primitive_trace program (compiled_halt_trace he 0 8), hs⟩

end Sudoku.SudokuContextProgram

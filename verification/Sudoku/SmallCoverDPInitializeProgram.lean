import Sudoku.DPRecordMapLoop
import Sudoku.DPRecordEmitProgram
import OAI.Algorithms.SubexponentialSAT.CounterForPrograms
import OAI.Algorithms.SubexponentialSAT.Subexp.SelectorProgram

/-!
# Fixed-program initialization of a binary cover table

The input is a framed list of full-universe masks. The initial objective is
the empty binary word on the zero mask and a supplied binary sentinel on all
other masks. The sentinel is copied as a word; its numeric value is never
expanded in unary. The loop emits raw key/value frame pairs and has fixed
register, stack and control sizes, independently of the number of masks.
-/

namespace Sudoku.SmallCoverDPInitializeProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 8 6
abbrev Code := Cmd 8 6

/-- Source0, mask1, output2, scratch3, parser/value4, preserved sentinel5. -/
def ports : RecordPrograms.Ports 8 6 where
  tag := 5
  present := 6
  found := 7
  source := 0
  payload := 4
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def lowRegs : Fin 3 → Fin 8 := ![0, 1, 2]

theorem lowRegs_injective : Function.Injective lowRegs := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [lowRegs]

def zeroPorts : CounterForPrograms.Ports 8 6 where
  register := ⟨lowRegs, lowRegs_injective⟩
  counter := 1
  scratch := 3
  counter_ne_scratch := by decide

def valuePorts : Fin 4 → Fin 6 := ![0, 4, 2, 3]
def keyPorts : Fin 4 → Fin 6 := ![0, 1, 2, 3]

theorem valuePorts_injective : Function.Injective valuePorts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [valuePorts]

theorem keyPorts_injective : Function.Injective keyPorts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [keyPorts]

def initial (sentinel mask : List Bool) : List Bool :=
  if CounterPrograms.isZero mask then [] else sentinel

theorem initial_length_le (sentinel mask : List Bool) :
    (initial sentinel mask).length ≤ sentinel.length := by
  unfold initial
  split <;> simp

def pair (sentinel mask : List Bool) : List Bool :=
  Encoding.frame mask ++ Encoding.frame (initial sentinel mask)

def moveMask : Code := .call (StackRoutines.transferProgram 4 1 0 1)
def choose : Code := .ite 2 (.base .skip)
  (.call (StackRoutines.copyProgram 5 4 3 0 1))
def emitValue : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram lowRegs valuePorts)
def emitKey : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.emitFrameProgram lowRegs keyPorts)
def callback : Code := .seq moveMask (.seq (CounterForPrograms.zeroCmd zeroPorts)
  (.seq choose (.seq emitValue emitKey)))
def command : Code := RecordPrograms.iterate ports callback
def program := compiled command 0 2

def HighSame (a b : Data) : Prop :=
  ∀ i : Fin 8, 3 ≤ i.val → b.regs i = a.regs i

theorem HighSame.trans {a b c : Data} (hab : HighSame a b) (hbc : HighSame b c) :
    HighSame a c := fun i hi => (hbc i hi).trans (hab i hi)

private theorem high_ne_low (i : Fin 8) (hi : 3 ≤ i.val) :
    ¬ ∃ j, lowRegs j = i := by
  rintro ⟨j, rfl⟩
  fin_cases j <;> simp [lowRegs] at hi

def moved (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 4 1 d.stacks⟩

theorem moveMask_eval (d : Data) (mask : List Bool)
    (h1 : d.stacks 1 = []) (h4 : d.stacks 4 = mask.reverse) :
    Eval moveMask (3 * mask.length + 3) d (moved d) ∧
      (moved d).stacks = Function.update (Function.update d.stacks 4 []) 1 mask ∧
      HighSame d (moved d) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Eval.call
    simpa [moveMask, moved, ListRegisterProgram.Run, StructuredProgram.State.withPC, h4] using
      ListRegisterProgram.transfer_run (4 : Fin 6) 1 (0 : Fin 8) 1
        (by decide) (by decide) d.regs d.stacks
  · funext i
    fin_cases i <;> simp [moved, StackRoutines.transferStacks, h1, h4]
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simp [moved, readRegs, h0, h1]

theorem zero_eval (d : Data) (h3 : d.stacks 3 = []) :
    Eval (CounterForPrograms.zeroCmd zeroPorts) (8 * (d.stacks 1).length + 6)
      d (CounterForPrograms.zeroResult zeroPorts d) ∧
    (CounterForPrograms.zeroResult zeroPorts d).stacks = d.stacks ∧
    (CounterForPrograms.zeroResult zeroPorts d).regs 2 = CounterPrograms.isZero (d.stacks 1) ∧
    HighSame d (CounterForPrograms.zeroResult zeroPorts d) := by
  refine ⟨CounterForPrograms.zero_eval zeroPorts d h3, ?_, ?_, ?_⟩
  · exact CounterForPrograms.install_stacks_self zeroPorts d false false _ h3
  · exact CounterForPrograms.install_register zeroPorts d false false _ _ [] 2
  · intro i hi
    apply embedState_register_frame
    exact high_ne_low i hi

theorem choose_eval (d : Data) (mask sentinel : List Bool)
    (hflag : d.regs 2 = CounterPrograms.isZero mask)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h5 : d.stacks 5 = sentinel) :
    ∃ n ≤ 7 * sentinel.length + 6, ∃ e : Data,
      Eval choose n d e ∧
      e.stacks = Function.update d.stacks 4 (initial sentinel mask) ∧ HighSame d e := by
  cases hz : CounterPrograms.isZero mask with
  | true =>
      refine ⟨1, by omega, d, ?_, ?_, fun _ _ => rfl⟩
      · exact Eval.ite_true (by simpa [hz] using hflag) (Eval.base (.skip d))
      · simp [initial, hz, h4]
  | false =>
      let e : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks 5 4 d.stacks⟩
      have hcopy : Eval (.call (StackRoutines.copyProgram 5 4 3 0 1))
          (7 * sentinel.length + 5) d e := by
        apply Eval.call
        simpa [e, ListRegisterProgram.Run, StructuredProgram.State.withPC, h5] using
          ListRegisterProgram.copy_run (5 : Fin 6) 4 3 (0 : Fin 8) 1
            (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h3
      refine ⟨7 * sentinel.length + 5 + 1, by omega, e,
        Eval.ite_false (by simpa [hz] using hflag) hcopy, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [e, initial, hz, StackRoutines.copyStacks, h4, h5]
      · intro i hi
        have h0 : i ≠ 0 := by intro h; subst i; simp at hi
        have h1 : i ≠ 1 := by intro h; subst i; simp at hi
        simp [e, readRegs, h0, h1]

/-- One complete initializer callback. The only lasting stack change is
prepending the key and initial-value frames to the output. -/
theorem callback_eval (d : Data) (mask sentinel : List Bool)
    (h1 : d.stacks 1 = []) (h3 : d.stacks 3 = [])
    (h4 : d.stacks 4 = mask.reverse) (h5 : d.stacks 5 = sentinel) :
    ∃ n ≤ 19 * mask.length + 15 * sentinel.length + 39, ∃ e : Data,
      Eval callback n d e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks 1 []) 4 [])
        2 (pair sentinel mask ++ d.stacks 2) ∧ HighSame d e := by
  obtain ⟨hm, hms, hmh⟩ := moveMask_eval d mask h1 h4
  obtain ⟨hz, hzs, hzf, hzh⟩ := zero_eval (moved d) (by simp [hms, h3])
  let z := CounterForPrograms.zeroResult zeroPorts (moved d)
  have hz1 : z.stacks 1 = mask := by simp [z, hzs, hms]
  have hz3 : z.stacks 3 = [] := by simp [z, hzs, hms, h3]
  have hz4 : z.stacks 4 = [] := by simp [z, hzs, hms]
  have hz5 : z.stacks 5 = sentinel := by simp [z, hzs, hms, h5]
  obtain ⟨nc, hnc, c, hc, hcs, hch⟩ := choose_eval z mask sentinel
    (by simpa [hms] using hzf) hz3 hz4 hz5
  obtain ⟨v, hv, hvs, hvh⟩ := DPRecordEmitProgram.emitFrame_lifted_eval
    lowRegs valuePorts lowRegs_injective valuePorts_injective c (by
      simpa [valuePorts, hcs] using hz3)
  obtain ⟨e, he, hes, heh⟩ := DPRecordEmitProgram.emitFrame_lifted_eval
    lowRegs keyPorts lowRegs_injective keyPorts_injective v (by
      simp [keyPorts, hvs, valuePorts, hcs, hz3])
  have hc4 : c.stacks 4 = initial sentinel mask := by simp [hcs]
  have hv1 : v.stacks 1 = mask := by simp [hvs, valuePorts, hcs, hz1]
  have hlen := initial_length_le sentinel mask
  have hrun := hm.seq (hz.seq (hc.seq (hv.seq he)))
  have hm1 : (moved d).stacks 1 = mask := by simp [hms]
  change Eval callback ((3 * mask.length + 3) + ((8 * ((moved d).stacks 1).length + 6) +
    (nc + ((8 * (c.stacks 4).length + 12) + (8 * (v.stacks 1).length + 12))))) d e at hrun
  rw [hm1, hc4, hv1] at hrun
  refine ⟨(3 * mask.length + 3) + ((8 * mask.length + 6) +
      (nc + ((8 * (initial sentinel mask).length + 12) + (8 * mask.length + 12)))),
    by omega, e, hrun, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [hes, hvs, valuePorts, keyPorts, hcs, z, hzs, hms,
      pair, List.append_assoc]
  · have hvhigh : HighSame c v := fun i hi => hvh i (high_ne_low i hi)
    have hehigh : HighSame v e := fun i hi => heh i (high_ne_low i hi)
    exact hmh.trans (hzh.trans (hch.trans (hvhigh.trans hehigh)))

def Quiet (sentinel : List Bool) (d : Data) : Prop :=
  d.stacks 1 = [] ∧ d.stacks 3 = [] ∧ d.stacks 4 = [] ∧ d.stacks 5 = sentinel

def Effect (sentinel mask : List Bool) (before after : Data) : Prop :=
  after.stacks = Function.update before.stacks 2 (pair sentinel mask ++ before.stacks 2)

theorem callback_contract (sentinel : List Bool) (masks : List (List Bool)) :
    DPRecordMapLoop.OnRecords ports callback
      (fun mask => 19 * mask.length + 15 * sentinel.length + 39)
      (Quiet sentinel) (Effect sentinel) masks := by
  intro mask _ tail base hquiet
  rcases hquiet with ⟨h1, h3, h4, h5⟩
  let a := RecordPrograms.state ports base false true false tail mask.reverse
  obtain ⟨n, hn, e, he, hes, heh⟩ := callback_eval a mask sentinel
    (by simp [a, ports, RecordPrograms.state, h1])
    (by simp [a, ports, RecordPrograms.state, h3])
    (by simp [a, ports, RecordPrograms.state])
    (by simp [a, ports, RecordPrograms.state, h5])
  let next : Data := ⟨e.regs, Function.update base.stacks 2 (pair sentinel mask ++ base.stacks 2)⟩
  refine ⟨n, next, hn, ?_, rfl, ?_⟩
  · simp [Quiet, next, h1, h3, h4, h5]
  · have hend : RecordPrograms.state ports next false true false tail [] = e := by
      apply CounterForPrograms.data_ext
      · funext i
        fin_cases i <;> simp [ports, RecordPrograms.state, next]
        · simpa [a, ports, RecordPrograms.state] using (heh 5 (by decide)).symm
        · simpa [a, ports, RecordPrograms.state] using (heh 6 (by decide)).symm
        · simpa [a, ports, RecordPrograms.state] using (heh 7 (by decide)).symm
      · funext i
        fin_cases i <;> simp [ports, RecordPrograms.state, next, hes, a, h1, h3, h4]
    rwa [hend]

/-- A complete dynamic scan of the supplied masks, with all temporary
stacks restored and the sentinel word preserved. -/
theorem command_eval (sentinel : List Bool) (masks : List (List Bool))
    (base : Data) (hquiet : Quiet sentinel base) (v pr f : Bool) :
    ∃ n ≤ 3 + RecordPrograms.budget
        (fun mask => 19 * mask.length + 15 * sentinel.length + 39) masks,
      ∃ next : Data, Quiet sentinel next ∧
      next.stacks 2 =
        Subexp.SelectorProgram.rawRecords
          (masks.reverse.map (fun mask => (mask, initial sentinel mask))) ++ base.stacks 2 ∧
      Eval command n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id masks) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, next, hn, hnext, hvisit, he⟩ := DPRecordMapLoop.iterate_run ports callback
    (fun mask => 19 * mask.length + 15 * sentinel.length + 39)
    (Quiet sentinel) (Effect sentinel) masks (callback_contract sentinel masks)
    [] base hquiet v pr f
  have hout := DPRecordMapLoop.visits_output (Effect sentinel) (pair sentinel) 2
    (fun mask a b h => by
      change b.stacks = Function.update a.stacks 2 (pair sentinel mask ++ a.stacks 2) at h
      simp [h]) hvisit
  rw [DPRecordMapLoop.prependFold_eq] at hout
  have hwire : (masks.reverse.map (pair sentinel)).flatten =
      Subexp.SelectorProgram.rawRecords
        (masks.reverse.map (fun mask => (mask, initial sentinel mask))) := by
    simp only [Subexp.SelectorProgram.rawRecords, List.flatMap_map]
    rfl
  rw [hwire] at hout
  exact ⟨n, hn, next, hnext, hout, by simpa [command] using he⟩

theorem command_eval_bound (sentinel : List Bool) (masks : List (List Bool))
    (W : ℕ) (hwidth : ∀ mask ∈ masks, mask.length ≤ W)
    (base : Data) (hquiet : Quiet sentinel base) (v pr f : Bool) :
    ∃ n ≤ 3 + masks.length * (25 * W + 15 * sentinel.length + 46),
      ∃ next : Data, Quiet sentinel next ∧
      next.stacks 2 =
        Subexp.SelectorProgram.rawRecords
          (masks.reverse.map (fun mask => (mask, initial sentinel mask))) ++ base.stacks 2 ∧
      Eval command n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id masks) [])
        (RecordPrograms.state ports next false true false [] []) := by
  obtain ⟨n, hn, next, hq, hout, he⟩ := command_eval sentinel masks base hquiet v pr f
  have hb := DPRecordMapLoop.budget_le
    (fun mask => 19 * mask.length + 15 * sentinel.length + 39) masks W
    (19 * W + 15 * sentinel.length + 39) hwidth (fun mask hm => by
      have hw := hwidth mask hm
      omega)
  refine ⟨n, ?_, next, hq, hout, he⟩
  have hc : 6 * W + (19 * W + 15 * sentinel.length + 39) + 7 =
      25 * W + 15 * sentinel.length + 46 := by omega
  rw [hc] at hb
  omega

/-- The complete initialized table is produced by the compiled finite
instruction program, not by a table constructor treated as an instruction. -/
theorem program_runs (sentinel : List Bool) (masks : List (List Bool))
    (W : ℕ) (hwidth : ∀ mask ∈ masks, mask.length ≤ W)
    (base : Data) (hquiet : Quiet sentinel base) (v pr f : Bool) :
    ∃ next : Data, Quiet sentinel next ∧
      next.stacks 2 =
        Subexp.SelectorProgram.rawRecords
          (masks.reverse.map (fun mask => (mask, initial sentinel mask))) ++ base.stacks 2 ∧
      RunsIn program (4 + masks.length * (25 * W + 15 * sentinel.length + 46))
        ((RecordPrograms.state ports base v pr f (Encoding.encodeList id masks) []).withPC
          (some program.entry))
        ((RecordPrograms.state ports next false true false [] []).withPC none) := by
  obtain ⟨n, hn, next, hq, hout, he⟩ :=
    command_eval_bound sentinel masks W hwidth base hquiet v pr f
  exact ⟨next, hq, hout, n + 1, by omega, compiled_halt_trace he 0 2⟩

theorem primitive_runs (sentinel : List Bool) (masks : List (List Bool))
    (W : ℕ) (hwidth : ∀ mask ∈ masks, mask.length ≤ W)
    (base : Data) (hquiet : Quiet sentinel base) (v pr f : Bool) :
    ∃ next : Data, Quiet sentinel next ∧
      next.stacks 2 =
        Subexp.SelectorProgram.rawRecords
          (masks.reverse.map (fun mask => (mask, initial sentinel mask))) ++ base.stacks 2 ∧
      Computation.RunsIn (BitProgram.primitive program).step
        (BitProgram.primitiveOverhead program *
          (4 + masks.length * (25 * W + 15 * sentinel.length + 46)))
        (BitProgram.primitiveCfg program
          ((RecordPrograms.state ports base v pr f (Encoding.encodeList id masks) []).withPC
            (some program.entry)))
        (BitProgram.primitiveCfg program
          ((RecordPrograms.state ports next false true false [] []).withPC none)) := by
  obtain ⟨next, hq, hout, he⟩ := program_runs sentinel masks W hwidth base hquiet v pr f
  exact ⟨next, hq, hout, BitProgram.primitive_execution program he⟩

end Sudoku.SmallCoverDPInitializeProgram

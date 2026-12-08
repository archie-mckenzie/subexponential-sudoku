import Sudoku.PreprocessingBits
import OAI.Algorithms.SubexponentialSAT.CounterForPrograms
import OAI.Algorithms.SubexponentialSAT.ExecClauseLookupProgram

/-!
# Executing the candidate restriction in the weighted-cover family loop

The edge and target masks are copied, subtracted bit by bit, and scanned for
zero. One membership bit gates the result. The original masks survive, and
all four work stacks are restored empty. The source program has fixed control
on 20 Boolean registers and 35 stacks, independently of every input length.
-/

namespace Sudoku.SmallCoverDPEdgeFilter

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 35
abbrev Code := Cmd 20 35

def KeepsLoop (a b : Data) : Prop := b.regs 16 = a.regs 16

theorem KeepsLoop.trans {a b c : Data} (hab : KeepsLoop a b) (hbc : KeepsLoop b c) :
    KeepsLoop a c := Eq.trans hbc hab

abbrev atom (op : StructuredProgram.Atom 20 35) : Code := .base (.atom op)

theorem atom_eval (op : StructuredProgram.Atom 20 35) (d : Data) :
    Eval (atom op) 1 d (op.eval d) := .base (.atom _ _)

abbrev copy (src dst : Fin 35) : Code :=
  .call (StackRoutines.copyProgram src dst 30 0 1)

def copied (src dst : Fin 35) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩

theorem copy_eval (src dst : Fin 35) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 30) (htd : (30 : Fin 35) ≠ dst)
    (htmp : d.stacks 30 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) := by
  exact Eval.call _ (ListRegisterProgram.copy_run src dst 30 0 1
    hsd hst htd (by decide) d.regs d.stacks htmp)

theorem copied_loop (src dst : Fin 35) (d : Data) : KeepsLoop d (copied src dst d) := by
  simp [KeepsLoop, copied, readRegs]

abbrev clear : Code := .call (StackRoutines.clearProgram 17 0 1)

def cleared (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks 17 d.stacks⟩

theorem clear_eval (d : Data) :
    Eval clear (2 * (d.stacks 17).length + 3) d (cleared d) := by
  exact Eval.call _ (ListRegisterProgram.clear_run (17 : Fin 35) (0 : Fin 20) 1
    d.regs d.stacks)

theorem cleared_loop (d : Data) : KeepsLoop d (cleared d) := by
  simp [KeepsLoop, cleared, readRegs]

def lowRegs : Fin 5 → Fin 20 := Fin.castAdd 15
def differencePorts : Fin 3 → Fin 35 := ![17, 13, 24]

abbrev difference : Code := .call (ProgramLinking.liftProgram
  (PreprocessingBits.wordProgram .difference) lowRegs differencePorts)

theorem lowRegs_injective : Function.Injective lowRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 20 => x.val) h

theorem differencePorts_injective : Function.Injective differencePorts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [differencePorts]

/-- The destructive bitwise routine is framed by the copied operand stacks. -/
theorem difference_eval (d : Data) (h24 : d.stacks 24 = [])
    (hwidth : (d.stacks 17).length = (d.stacks 13).length) :
    ∃ n ≤ 12 * ((d.stacks 17).length + 1), ∃ e : Data,
      Eval difference n d e ∧
      e.stacks = Function.update (Function.update d.stacks 17
        (List.zipWith (PreprocessingBits.gate .difference) (d.stacks 17) (d.stacks 13))) 13 [] ∧
      KeepsLoop d e := by
  obtain ⟨rf, n, hn, ht⟩ := PreprocessingBits.word_run .difference
    (d.regs ∘ lowRegs) (d.stacks 17) (d.stacks 13) hwidth
  let a : State 5 3 := ⟨d.regs ∘ lowRegs,
    PreprocessingBits.stackState (d.stacks 17) (d.stacks 13) []⟩
  let b : State 5 3 := ⟨rf, PreprocessingBits.stackState
    (List.zipWith (PreprocessingBits.gate .difference) (d.stacks 17) (d.stacks 13)) [] []⟩
  have hi : embedState lowRegs differencePorts d a = d := by
    apply ExecClauseLookupProgram.embed_eq _ _ lowRegs_injective differencePorts_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> simp [a, differencePorts, h24]
    · intro i hi; rfl
  have hentry : (PreprocessingBits.wordProgram .difference).entry = 0 := rfl
  have htr : Trace (PreprocessingBits.wordProgram .difference) n
      (a.withPC (some (PreprocessingBits.wordProgram .difference).entry)) (b.withPC none) := by
    rw [hentry]
    exact ht
  have he := eval_call_lifted (PreprocessingBits.wordProgram .difference)
    lowRegs differencePorts d lowRegs_injective differencePorts_injective htr
  rw [hi] at he
  refine ⟨n, hn, embedState lowRegs differencePorts d b, he, ?_, ?_⟩
  · funext i
    by_cases his : ∃ j, differencePorts j = i
    · obtain ⟨j, rfl⟩ := his
      rw [embedState_stack _ _ _ _ differencePorts_injective]
      fin_cases j <;> simp [b, differencePorts, h24]
    · rw [embedState_stack_frame _ _ _ _ i his]
      have h17 : i ≠ 17 := by intro h; exact his ⟨0, h.symm⟩
      have h13 : i ≠ 13 := by intro h; exact his ⟨1, h.symm⟩
      simp [h17, h13]
  · apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hval := congrArg (fun x : Fin 20 => x.val) hj
    have hjlt := j.isLt
    simp [lowRegs] at hval
    omega

def zeroPorts : CounterForPrograms.Ports 20 35 where
  register := ⟨![0, 1, 2], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  counter := 17
  scratch := 24
  counter_ne_scratch := by decide

abbrev zero : Code := CounterForPrograms.zeroCmd zeroPorts

theorem zero_eval (d : Data) (h24 : d.stacks 24 = []) :
    ∃ e : Data, Eval zero (8 * (d.stacks 17).length + 6) d e ∧
      e.stacks = d.stacks ∧ e.regs 2 = CounterPrograms.isZero (d.stacks 17) ∧
      KeepsLoop d e := by
  let e := CounterForPrograms.zeroResult zeroPorts d
  refine ⟨e, CounterForPrograms.zero_eval zeroPorts d h24, ?_, ?_, ?_⟩
  · exact CounterForPrograms.install_stacks_self zeroPorts d _ _ _ h24
  · exact CounterForPrograms.install_register zeroPorts d false false
      (CounterPrograms.isZero (d.stacks 17)) (d.stacks 17) [] 2
  · apply embedState_register_frame
    rintro ⟨j, hj⟩
    change (![0, 1, 2] : Fin 3 → Fin 20) j = 16 at hj
    fin_cases j <;> norm_num at hj

abbrev command : Code :=
  .seq (copy 12 17) (.seq (copy 26 13) (.seq difference
    (.seq zero (.seq (atom (.copy 17 2)) (.seq clear
      (.seq (atom (.pop 31 18 19)) (atom (.band 17 18 17))))))))

def program := compiled command (12 : Fin 35) 17

def accepts (selected : Bool) (edge target : List Bool) : Bool :=
  selected && CounterPrograms.isZero
    (List.zipWith (PreprocessingBits.gate .difference) edge target)

theorem isZero_iff_all_false (bits : List Bool) :
    CounterPrograms.isZero bits = true ↔ ∀ bit ∈ bits, bit = false := by
  induction bits with
  | nil => simp [CounterPrograms.isZero]
  | cons bit bits ih => cases bit <;> simp [CounterPrograms.isZero, ih]

theorem mask_zero_iff {N : ℕ} (s : Finset (Fin N)) :
    CounterPrograms.isZero (PreprocessingBits.mask id s) = true ↔ s = ∅ := by
  rw [isZero_iff_all_false]
  constructor
  · intro h
    have hnone : ∀ i : Fin N, i ∉ s := by
      simpa [PreprocessingBits.mask, List.forall_mem_ofFn_iff] using h
    ext i
    simp [hnone i]
  · intro h
    subst s
    simp [PreprocessingBits.mask, List.forall_mem_ofFn_iff]

/-- The machine's Boolean branch is precisely the selected-edge restriction
used in the small-target mathematical dynamic program. -/
theorem accepts_mask_iff {N : ℕ} (selected : Bool) (edge target : Finset (Fin N)) :
    accepts selected (PreprocessingBits.mask id edge) (PreprocessingBits.mask id target) = true ↔
      selected = true ∧ edge ⊆ target := by
  simp only [accepts, PreprocessingBits.mask_difference, Bool.and_eq_true,
    mask_zero_iff, Finset.sdiff_eq_empty_iff_subset]

/-- Actual execution of one family filter. Every copy, bitwise operation,
zero-test, membership read and scratch cleanup is included in the bound. -/
theorem command_eval (d : Data) (selected : Bool) (rest : List Bool)
    (h13 : d.stacks 13 = []) (h17 : d.stacks 17 = [])
    (h24 : d.stacks 24 = []) (h30 : d.stacks 30 = [])
    (h31 : d.stacks 31 = selected :: rest)
    (hwidth : (d.stacks 12).length = (d.stacks 26).length) :
    ∃ n ≤ 64 * ((d.stacks 12).length + (d.stacks 26).length + 1), ∃ e : Data,
      Eval command n d e ∧ e.stacks = Function.update d.stacks 31 rest ∧
      e.regs 17 = accepts selected (d.stacks 12) (d.stacks 26) ∧ KeepsLoop d e := by
  let a := copied 12 17 d
  let b := copied 26 13 a
  let bits := List.zipWith (PreprocessingBits.gate .difference) (d.stacks 12) (d.stacks 26)
  have ha := copy_eval 12 17 d (by decide) (by decide) (by decide) h30
  have hb := copy_eval 26 13 a (by decide) (by decide) (by decide)
    (by simp [a, copied, StackRoutines.copyStacks, h30])
  have ha26 : a.stacks 26 = d.stacks 26 := by simp [a, copied, StackRoutines.copyStacks]
  have hb17 : b.stacks 17 = d.stacks 12 := by
    simp [b, a, copied, StackRoutines.copyStacks, h17]
  have hb13 : b.stacks 13 = d.stacks 26 := by
    simp [b, a, copied, StackRoutines.copyStacks, h13]
  obtain ⟨n, hn, c, hc, hcs, hcl⟩ := difference_eval b
    (by simp [b, a, copied, StackRoutines.copyStacks, h24])
    (by simpa only [hb17, hb13] using hwidth)
  have hcst : c.stacks = Function.update d.stacks 17 bits := by
    rw [hcs, hb17, hb13]
    funext i
    by_cases hi13 : i = 13 <;> by_cases hi17 : i = 17 <;>
      simp [b, a, copied, StackRoutines.copyStacks, bits, hi13, hi17, h13, h17]
  have hc17 : c.stacks 17 = bits := by simp [hcst]
  obtain ⟨z, hz, hzs, hz2, hzl⟩ := zero_eval c (by simp [hcst, h24])
  let f := (StructuredProgram.Atom.copy (17 : Fin 20) 2).eval z
  let g := cleared f
  let p := (StructuredProgram.Atom.pop (31 : Fin 35) (18 : Fin 20) 19).eval g
  let e := (StructuredProgram.Atom.band (17 : Fin 20) 18 17).eval p
  have hf : Eval (atom (.copy 17 2)) 1 z f := atom_eval _ _
  have hg := clear_eval f
  have hp : Eval (atom (.pop 31 18 19)) 1 g p := atom_eval _ _
  have he : Eval (atom (.band 17 18 17)) 1 p e := atom_eval _ _
  have hfstack : f.stacks = c.stacks := by
    simpa [f, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr] using hzs
  have hgstack : g.stacks = d.stacks := by
    rw [show g.stacks = StackRoutines.clearStacks 17 f.stacks from rfl, hfstack, hcst]
    funext i
    by_cases hi : i = 17 <;> simp [StackRoutines.clearStacks, hi, h17]
  have hf17 : f.regs 17 = CounterPrograms.isZero bits := by
    simpa [f, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, hc17] using hz2
  have hg17 : g.regs 17 = CounterPrograms.isZero bits := by
    simpa [g, cleared, readRegs] using hf17
  have hgf : KeepsLoop z g := by
    change (readRegs f.regs 0 1 none) 16 = z.regs 16
    simp [f, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs]
  have hfinal : e.stacks = Function.update d.stacks 31 rest := by
    simp [e, p, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, hgstack, h31]
  have hflag : e.regs 17 = accepts selected (d.stacks 12) (d.stacks 26) := by
    simp [e, p, accepts, bits, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs, hgstack, h31, hg17]
  have hlast : KeepsLoop g e := by
    simp [KeepsLoop, e, p, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, readRegs]
  have hlen : bits.length ≤ (d.stacks 12).length := by simp [bits, List.length_zipWith]
  have hrun := ha.seq (hb.seq (hc.seq (hz.seq (hf.seq (hg.seq (hp.seq he))))))
  rw [ha26, hc17, hfstack, hc17] at hrun
  refine ⟨(7 * (d.stacks 12).length + 5) + ((7 * (d.stacks 26).length + 5) +
    (n + ((8 * bits.length + 6) + (1 + ((2 * bits.length + 3) + (1 + 1)))))),
    ?_, e, hrun, hfinal, hflag, ?_⟩
  · rw [hb17] at hn
    omega
  · exact (copied_loop 12 17 d).trans ((copied_loop 26 13 a).trans
      (hcl.trans (hzl.trans (hgf.trans hlast))))

/-- Lowering the fixed filter to the primitive machine adds only the
compiler's program-dependent constant. -/
theorem primitive_runs (d : Data) (selected : Bool) (rest : List Bool)
    (h13 : d.stacks 13 = []) (h17 : d.stacks 17 = [])
    (h24 : d.stacks 24 = []) (h30 : d.stacks 30 = [])
    (h31 : d.stacks 31 = selected :: rest)
    (hwidth : (d.stacks 12).length = (d.stacks 26).length) :
    ∃ e : Data, Computation.RunsIn (BitProgram.primitive program).step
      (primitiveOverhead program *
        (64 * ((d.stacks 12).length + (d.stacks 26).length + 1) + 1))
      (primitiveCfg program (d.withPC (some program.entry)))
      (primitiveCfg program (e.withPC none)) ∧
      e.stacks = Function.update d.stacks 31 rest ∧
      e.regs 17 = accepts selected (d.stacks 12) (d.stacks 26) ∧ KeepsLoop d e := by
  obtain ⟨n, hn, e, he, hs, hf, hl⟩ :=
    command_eval d selected rest h13 h17 h24 h30 h31 hwidth
  refine ⟨e, BitProgram.primitive_execution program ?_, hs, hf, hl⟩
  exact ⟨n + 1, by omega, compiled_halt_trace he (12 : Fin 35) 17⟩

end Sudoku.SmallCoverDPEdgeFilter

import OAI.Algorithms.SubexponentialSAT.TupleGuardProgram
import OAI.Algorithms.SubexponentialSAT.BinaryPrograms
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-!
# A concrete binary min-plus cell

The finite program below executes binary addition, comparison and copying
using actual instruction traces. Its operands are binary words, not unary
encodings of the (possibly exponentially large) weights.
-/

namespace Sudoku.MinPlusCellProgram

open OAI.Algorithms.SubexponentialSAT
open StructuredCalls BinaryArithmetic

abbrev Data := State 13 9
abbrev Code := Cmd 13 9

def addPorts : Fin 3 → Fin 9 := ![1, 2, 4]

theorem addPorts_injective : Function.Injective addPorts := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [addPorts]

def addCall : Code := .call (ProgramLinking.liftProgram
  BinaryPrograms.Add.littleEndianProgram TupleGuardProgram.workReg addPorts)

def addCmd : Code := .seq (.base (.atom (.set 0 false))) addCall

private theorem extend_restrict {α β γ : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict (d : Data) :
    embedState TupleGuardProgram.workReg addPorts d
      ⟨d.regs ∘ TupleGuardProgram.workReg, d.stacks ∘ addPorts⟩ = d := by
  unfold embedState
  rw [extend_restrict _ TupleGuardProgram.workReg_injective,
    extend_restrict _ addPorts_injective]

/-- Actual binary addition on stacks1/2, with stack4 as temporary storage.
The operands are consumed and their sum is returned on stack1. -/
theorem add_eval (d : Data) (h4 : d.stacks 4 = []) :
    ∃ n ≤ 16 * (max (d.stacks 1).length (d.stacks 2).length + 1) + 1,
      ∃ e : Data, Eval addCmd n d e ∧
        e.stacks 1 = add (d.stacks 1) (d.stacks 2) ∧
        e.stacks 2 = [] ∧ e.stacks 4 = [] ∧
        ∀ i : Fin 9, i ≠ 1 → i ≠ 2 → i ≠ 4 → e.stacks i = d.stacks i := by
  let d0 := (StructuredProgram.Atom.set (r := 13) (s := 9) 0 false).eval d
  let regs := d0.regs ∘ TupleGuardProgram.workReg
  have hcarry : regs 0 = false := by
    simp [regs, d0, TupleGuardProgram.workReg, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, BitProgram.execInstr]
  obtain ⟨rf, n, hn, hrun⟩ := BinaryPrograms.Add.littleEndian_run regs (d.stacks 1) (d.stacks 2)
  have hinput : BinaryPrograms.Add.stackState (d.stacks 1) (d.stacks 2) [] =
      d0.stacks ∘ addPorts := by
    funext i
    fin_cases i <;> simp [BinaryPrograms.Add.stackState, addPorts, d0,
      StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, BitProgram.execInstr, h4]
  have hout : addCarry (regs 0) (d.stacks 1) (d.stacks 2) =
      add (d.stacks 1) (d.stacks 2) := by rw [hcarry]; rfl
  rw [hinput, hout] at hrun
  let out : StructuredProgram.State 8 3 :=
    ⟨rf, BinaryPrograms.Add.stackState (add (d.stacks 1) (d.stacks 2)) [] []⟩
  let e := embedState TupleGuardProgram.workReg addPorts d0 out
  have hcall := eval_call_lifted BinaryPrograms.Add.littleEndianProgram
    TupleGuardProgram.workReg addPorts d0 TupleGuardProgram.workReg_injective
    addPorts_injective (a := ⟨regs, d0.stacks ∘ addPorts⟩) (b := out) hrun
  have hin : embedState TupleGuardProgram.workReg addPorts d0
      ⟨regs, d0.stacks ∘ addPorts⟩ = d0 := embed_restrict d0
  rw [hin] at hcall
  refine ⟨1 + n, by omega, e,
    .seq (.base (.atom _ _)) hcall, ?_, ?_, ?_, ?_⟩
  · exact embedState_stack _ _ _ _ addPorts_injective 0
  · exact embedState_stack _ _ _ _ addPorts_injective 1
  · exact embedState_stack _ _ _ _ addPorts_injective 2
  · intro i h1 h2 h4'
    apply embedState_stack_frame _ _ _ _ i
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [addPorts] at hj <;> subst i <;> contradiction

def minBits (xs ys : List Bool) : List Bool :=
  if toNat xs < toNat ys then xs else ys

@[simp] theorem toNat_minBits (xs ys : List Bool) :
    toNat (minBits xs ys) = min (toNat xs) (toNat ys) := by
  unfold minBits
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

theorem length_minBits (xs ys : List Bool) :
    (minBits xs ys).length ≤ max xs.length ys.length := by
  unfold minBits
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

def minimumCmd : Code :=
  .seq (TupleGuardProgram.copy 0 6)
    (.seq (TupleGuardProgram.copy 1 7)
      (.seq (TupleGuardProgram.compare 6 7)
        (.ite 0 (TupleGuardProgram.copy 0 3) (TupleGuardProgram.copy 1 3))))

/-- A comparison of retained copies chooses the smaller original operand.
This is the concrete minimum operation used after binary addition. -/
theorem minimum_eval_full (d : Data)
    (h3 : d.stacks 3 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 40 * ((d.stacks 0).length + (d.stacks 1).length + 1),
      ∃ e : Data, Eval minimumCmd n d e ∧
        toNat (e.stacks 3) = min (toNat (d.stacks 0)) (toNat (d.stacks 1)) ∧
        (e.stacks 3).length ≤ max (d.stacks 0).length (d.stacks 1).length ∧
        e.stacks = Function.update d.stacks 3 (minBits (d.stacks 0) (d.stacks 1)) := by
  let a := TupleGuardProgram.copied 0 6 d
  let b := TupleGuardProgram.copied 1 7 a
  have ha8 : a.stacks 8 = [] := by simp [a, TupleGuardProgram.copied, StackRoutines.copyStacks, h8]
  have ha1 : a.stacks 1 = d.stacks 1 := by simp [a, TupleGuardProgram.copied, StackRoutines.copyStacks]
  have hb6 : b.stacks 6 = d.stacks 0 := by
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks, h6]
  have hb7 : b.stacks 7 = d.stacks 1 := by
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks, h7]
  obtain ⟨c, hc, hcmp, _, hframe, hc6, hc7⟩ := TupleGuardProgram.compare_eval 6 7 (by decide) b
  have hc0 : c.stacks 0 = d.stacks 0 := by
    rw [hframe 0 (by decide) (by decide)]
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks]
  have hc1 : c.stacks 1 = d.stacks 1 := by
    rw [hframe 1 (by decide) (by decide)]
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks]
  have hc3 : c.stacks 3 = [] := by
    rw [hframe 3 (by decide) (by decide)]
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks, h3]
  have hc8 : c.stacks 8 = [] := by
    rw [hframe 8 (by decide) (by decide)]
    simp [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks, h8]
  rw [hb6, hb7] at hcmp
  have hcs : c.stacks = d.stacks := by
    funext i
    by_cases hi6 : i = 6
    · subst i; exact hc6.trans h6.symm
    by_cases hi7 : i = 7
    · subst i; exact hc7.trans h7.symm
    simpa [b, a, TupleGuardProgram.copied, StackRoutines.copyStacks, hi6, hi7] using
      hframe i hi6 hi7
  by_cases hlt : toNat (d.stacks 0) < toNat (d.stacks 1)
  · let e := TupleGuardProgram.copied 0 3 c
    have hsel := Eval.ite_true (no := TupleGuardProgram.copy 1 3) (by simpa [hlt] using hcmp)
      (TupleGuardProgram.copy_eval 0 3 c (by decide) (by decide) (by decide) hc8)
    have hrun := (TupleGuardProgram.copy_eval 0 6 d (by decide) (by decide) (by decide) h8).seq
      ((TupleGuardProgram.copy_eval 1 7 a (by decide) (by decide) (by decide) ha8).seq (hc.seq hsel))
    refine ⟨_, ?_, e, hrun, ?_, ?_, ?_⟩
    · rw [ha1, hb6, hb7, hc0]
      have hm := max_le (Nat.le_add_right (d.stacks 0).length (d.stacks 1).length)
        (Nat.le_add_left (d.stacks 1).length (d.stacks 0).length)
      omega
    · simp [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hc0, hc3, min_eq_left hlt.le]
    · simpa [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hc0, hc3] using
        le_max_left (d.stacks 0).length (d.stacks 1).length
    · funext i
      simp [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hcs, h3, minBits, hlt]
  · let e := TupleGuardProgram.copied 1 3 c
    have hsel := Eval.ite_false (yes := TupleGuardProgram.copy 0 3) (by simpa [hlt] using hcmp)
      (TupleGuardProgram.copy_eval 1 3 c (by decide) (by decide) (by decide) hc8)
    have hrun := (TupleGuardProgram.copy_eval 0 6 d (by decide) (by decide) (by decide) h8).seq
      ((TupleGuardProgram.copy_eval 1 7 a (by decide) (by decide) (by decide) ha8).seq (hc.seq hsel))
    refine ⟨_, ?_, e, hrun, ?_, ?_, ?_⟩
    · rw [ha1, hb6, hb7, hc1]
      have hm := max_le (Nat.le_add_right (d.stacks 0).length (d.stacks 1).length)
        (Nat.le_add_left (d.stacks 1).length (d.stacks 0).length)
      omega
    · simp [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hc1, hc3, min_eq_right (le_of_not_gt hlt)]
    · simpa [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hc1, hc3] using
        le_max_right (d.stacks 0).length (d.stacks 1).length
    · funext i
      simp [e, TupleGuardProgram.copied, StackRoutines.copyStacks, hcs, h3, minBits, hlt]

theorem minimum_eval (d : Data)
    (h3 : d.stacks 3 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 40 * ((d.stacks 0).length + (d.stacks 1).length + 1),
      ∃ e : Data, Eval minimumCmd n d e ∧
        toNat (e.stacks 3) = min (toNat (d.stacks 0)) (toNat (d.stacks 1)) ∧
        (e.stacks 3).length ≤ max (d.stacks 0).length (d.stacks 1).length := by
  obtain ⟨n, hn, e, he, hv, hl, _⟩ := minimum_eval_full d h3 h6 h7 h8
  exact ⟨n, hn, e, he, hv, hl⟩

def command : Code := .seq addCmd minimumCmd

theorem minplus_eval_full (d : Data)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 100 * ((d.stacks 0).length + (d.stacks 1).length + (d.stacks 2).length + 1),
      ∃ e : Data, Eval command n d e ∧
        toNat (e.stacks 3) = min (toNat (d.stacks 0))
          (toNat (d.stacks 1) + toNat (d.stacks 2)) ∧
        (e.stacks 3).length ≤ max (d.stacks 0).length
          (max (d.stacks 1).length (d.stacks 2).length + 1) ∧
        e.stacks = Function.update (Function.update (Function.update d.stacks
          1 (add (d.stacks 1) (d.stacks 2))) 2 [])
          3 (minBits (d.stacks 0) (add (d.stacks 1) (d.stacks 2))) := by
  obtain ⟨n, hn, a, ha, ha1, ha2, ha4, hf⟩ := add_eval d h4
  have ha0 := hf 0 (by decide) (by decide) (by decide)
  obtain ⟨m, hm, e, he, hv, hl, hs⟩ := minimum_eval_full a
    (by simpa [hf 3 (by decide) (by decide) (by decide)] using h3)
    (by simpa [hf 6 (by decide) (by decide) (by decide)] using h6)
    (by simpa [hf 7 (by decide) (by decide) (by decide)] using h7)
    (by simpa [hf 8 (by decide) (by decide) (by decide)] using h8)
  refine ⟨n + m, ?_, e, ha.seq he, ?_, ?_, ?_⟩
  · rw [ha0, ha1] at hm
    have hl := length_addCarry false (d.stacks 1) (d.stacks 2)
    change (add (d.stacks 1) (d.stacks 2)).length ≤ _ at hl
    have hmax := max_le (Nat.le_add_right (d.stacks 1).length (d.stacks 2).length)
      (Nat.le_add_left (d.stacks 2).length (d.stacks 1).length)
    omega
  · simpa only [ha0, ha1, toNat_add] using hv
  · rw [ha0, ha1] at hl
    exact hl.trans (max_le_max le_rfl (length_addCarry false _ _))
  · rw [hs, ha0, ha1]
    congr 1
    funext i
    fin_cases i <;> simp_all

theorem minplus_eval (d : Data)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 100 * ((d.stacks 0).length + (d.stacks 1).length + (d.stacks 2).length + 1),
      ∃ e : Data, Eval command n d e ∧
        toNat (e.stacks 3) = min (toNat (d.stacks 0))
          (toNat (d.stacks 1) + toNat (d.stacks 2)) := by
  obtain ⟨n, hn, e, he, hv, _, _⟩ := minplus_eval_full d h3 h4 h6 h7 h8
  exact ⟨n, hn, e, he, hv⟩

def program := StructuredCalls.compiled command (0 : Fin 9) 3

/-- A measured primitive-machine execution of the finite min-plus cell.
The supplied state contains the three binary operands on their fixed ports;
there is no assumed arithmetic evaluator or cost premise. -/
theorem primitive_minplus (d : Data)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ e : Data,
      Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
        (707 * ((d.stacks 0).length + (d.stacks 1).length + (d.stacks 2).length + 1))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (d.withPC (some program.entry)))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (e.withPC none)) ∧
      toNat (e.stacks 3) = min (toNat (d.stacks 0))
        (toNat (d.stacks 1) + toNat (d.stacks 2)) := by
  obtain ⟨n, hn, e, he, hv⟩ := minplus_eval d h3 h4 h6 h7 h8
  have ht := StructuredCalls.compiled_halt_trace he (0 : Fin 9) 3
  have hp := SqrtLogSpace.GuardedCompiler.primitive_execution program
    (show BitProgram.RunsIn program (n + 1)
      (d.withPC (some program.entry)) (e.withPC none) from ⟨_, le_rfl, ht⟩)
  exact ⟨e, hp.mono (by omega), hv⟩

end Sudoku.MinPlusCellProgram

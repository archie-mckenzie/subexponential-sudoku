import Sudoku.GreedySmallSizeGuardProgram
import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport

/-! Selection after a bounded root trial. Tape 0 holds the threshold, tapes
3 and 4 the previous and proposed roots, and tape 5 the proposed power. -/
namespace Sudoku.Frontier.DigitParamRootSelect

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open ArithmeticExpressionSupport (copyCmd clearCmd copy_eval clear_eval)
open BinaryArithmetic (toNat)

abbrev Data := StructuredProgram.State 8 16

def chosen (d : Data) : List Bool :=
  if toNat (d.stacks 5) ≤ toNat (d.stacks 0) then d.stacks 4 else d.stacks 3

def finish (d : Data) : Fin 16 → List Bool :=
  Function.update (Function.update (Function.update d.stacks 3 (chosen d)) 4 []) 5 []

private def ports : Fin 2 ↪ Fin 16 :=
  ⟨![8, 5], by decide⟩

private abbrev compareCmd : Cmd 8 16 :=
  .call (ProgramLinking.liftProgram GreedySmallSizeGuardProgram.program id ports)

private abbrev guardCmd : Cmd 8 16 :=
  .seq (copyCmd 0 8 15) compareCmd

private theorem guard_eval (d : Data) (h8 : d.stacks 8 = []) (h15 : d.stacks 15 = []) :
    ∃ t rf, Eval guardCmd t d ⟨rf, Function.update d.stacks 5 []⟩ ∧
      rf 0 = decide (toNat (d.stacks 5) ≤ toNat (d.stacks 0)) ∧
      t ≤ 20 * ((d.stacks 0).length + (d.stacks 5).length + 1) := by
  let a : Data := ⟨readRegs d.regs 0 1 none, Function.update d.stacks 8 (d.stacks 0)⟩
  have hc : Eval (copyCmd 0 8 15) _ d a := copy_eval 0 8 15 d (by decide) (by decide)
    (by decide) h8 h15
  obtain ⟨rf, ht, hv⟩ := GreedySmallSizeGuardProgram.guard_trace a.regs (d.stacks 0) (d.stacks 5)
  have he := eval_call_lifted GreedySmallSizeGuardProgram.program id ports a
    Function.injective_id ports.injective ht
  have hi : embedState id ports a (GreedySmallSizeGuardProgram.data a.regs (d.stacks 0)
      (d.stacks 5)) = a := by
    apply embedState_eq_of_ports id ports _ _ _ Function.injective_id ports.injective
    · intro i; rfl
    · intro i _; rfl
    · intro i
      fin_cases i <;> simp [a, ports, GreedySmallSizeGuardProgram.data]
    · intro i _; rfl
  let z : Data := ⟨rf, Function.update d.stacks 5 []⟩
  have ho : embedState id ports a (GreedySmallSizeGuardProgram.data rf [] []) = z := by
    apply embedState_eq_of_ports id ports _ _ _ Function.injective_id ports.injective
    · intro i; rfl
    · intro i hi; exact False.elim (hi ⟨i,rfl⟩)
    · intro i
      fin_cases i <;> simp [z, ports, GreedySmallSizeGuardProgram.data,h8]
    · intro i hi
      have hi8 : i ≠ 8 := fun h => hi ⟨0, h.symm⟩
      have hi5 : i ≠ 5 := fun h => hi ⟨1, h.symm⟩
      simp [z,a,hi8,hi5]
  rw [hi,ho] at he
  exact ⟨_,rf,hc.seq he,hv,by omega⟩

private abbrev replaceCmd : Cmd 8 16 :=
  .seq (clearCmd 3) (.seq (copyCmd 4 3 15) (clearCmd 4))

def command : Cmd 8 16 := .seq guardCmd (.ite 0 replaceCmd (clearCmd 4))

theorem select_eval (d : Data) (h8 : d.stacks 8 = []) (h15 : d.stacks 15 = []) :
    ∃ t rf, Eval command t d ⟨rf, finish d⟩ ∧
      t ≤ 100 * ((d.stacks 0).length + (d.stacks 3).length +
        (d.stacks 4).length + (d.stacks 5).length + 1) := by
  obtain ⟨t, rf, hg, hv, ht⟩ := guard_eval d h8 h15
  let a : Data := ⟨rf, Function.update d.stacks 5 []⟩
  by_cases h : toNat (d.stacks 5) ≤ toNat (d.stacks 0)
  · have ha : a.regs 0 = true := hv.trans (decide_eq_true h)
    let b : Data := ⟨readRegs a.regs 0 1 none, Function.update a.stacks 3 []⟩
    have hclear : Eval (clearCmd 3) _ a b := clear_eval 3 a
    let c : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 3 (b.stacks 4)⟩
    have hcopy : Eval (copyCmd 4 3 15) _ b c :=
      copy_eval 4 3 15 b (by decide) (by decide) (by decide) (by simp [b])
        (by simp [b,a,h15])
    have hlast := clear_eval 4 c
    have hend : Function.update c.stacks 4 [] = finish d := by
      funext i
      by_cases hi3 : i = 3 <;> by_cases hi4 : i = 4 <;> by_cases hi5 : i = 5 <;>
        simp_all [a,b,c,finish,chosen]
    rw [hend] at hlast
    have he := hg.seq (Eval.ite_true (no := clearCmd 4) ha (hclear.seq (hcopy.seq hlast)))
    refine ⟨_,_,he,?_⟩
    simp [c,b,a]
    omega
  · have ha : a.regs 0 = false := hv.trans (decide_eq_false h)
    have hlast := clear_eval 4 a
    have hend : Function.update a.stacks 4 [] = finish d := by
      funext i
      by_cases hi3 : i = 3 <;> by_cases hi4 : i = 4 <;> by_cases hi5 : i = 5 <;>
        simp_all [a,finish,chosen,Function.update_apply]
    rw [hend] at hlast
    have he := hg.seq (Eval.ite_false (yes := replaceCmd) ha hlast)
    refine ⟨_,_,he,?_⟩
    simp [a]
    omega

end Sudoku.Frontier.DigitParamRootSelect

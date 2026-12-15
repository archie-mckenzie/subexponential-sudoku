import OAI.Algorithms.SubexponentialSAT.PowerCalls
import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport

/-! A single exact integer-root trial forms a candidate and its power on two
fresh tapes. The parent loop owns the input, the current root and the counter. -/

namespace Sudoku.Frontier.DigitParamRootArithmetic

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open BinaryArithmetic (toNat)

abbrev Data := StructuredProgram.State 8 16

private def work (n : ℕ) (hn : n ≤ 8) : Fin n ↪ Fin 16 where
  toFun i := ⟨8 + i.val, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp_all

private def plusPorts : ArithmeticCalls.Ports 16 where
  left := 3
  right := 6
  out := 4
  work := work 5 (by decide)
  out_ne_left := by decide
  out_ne_right := by decide
  work_ne_left := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 3; omega
  work_ne_right := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 6; omega
  work_ne_out := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 4; omega

private def powPorts : PowerCalls.Ports 16 where
  base := 4
  exponent := 7
  out := 5
  work := work 7 (by decide)
  out_ne_base := by decide
  out_ne_exponent := by decide
  work_ne_base := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 4; omega
  work_ne_exponent := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 7; omega
  work_ne_out := by intro i; apply Fin.ne_of_val_ne; change 8 + i.val ≠ 5; omega

abbrev command : Cmd 8 16 :=
  .seq (ArithmeticCalls.addAt plusPorts) (PowerCalls.powerAt powPorts)

def result (d : Data) (candidate powered : List Bool) (rf : Fin 8 → Bool) : Data :=
  ⟨rf, Function.update (Function.update d.stacks 4 candidate) 5 powered⟩

theorem arithmetic_eval (e : ℕ) (d : Data) (h4 : d.stacks 4 = []) (h5 : d.stacks 5 = [])
    (hwork : ∀ i : Fin 16, 8 ≤ i.val → d.stacks i = [])
    (h1 : d.stacks 6 = [true]) (he : d.stacks 7 = e.bits) :
    ∃ t rf candidate powered,
      Eval command t d (result d candidate powered rf) ∧
      toNat candidate = toNat (d.stacks 3) + 1 ∧ toNat powered = (toNat candidate)^e ∧
      candidate.length ≤ (d.stacks 3).length + 2 ∧ powered.length ≤ 1 + e*candidate.length ∧
      t ≤ 100*((d.stacks 3).length+2)^2 + PowerPrograms.runtimeBound candidate e.bits +
        9*e.bits.length+8 := by
  have hr : ArithmeticCalls.Valid plusPorts d := ⟨h4, fun i => hwork _ (by change 8 ≤ 8+i.val; omega)⟩
  obtain ⟨t, rf, u, ht, hu, hlen, hcost⟩ := ArithmeticCalls.addAt_eval _ d hr
  change Eval _ t d ⟨rf, Function.update d.stacks 4 u⟩ at ht
  change toNat u = toNat (d.stacks 3) + toNat (d.stacks 6) at hu
  change u.length ≤ (d.stacks 3).length + (d.stacks 6).length + 1 at hlen
  change t ≤ 100*((d.stacks 3).length+(d.stacks 6).length+1)^2 at hcost
  rw [h1] at hu hlen hcost
  let a : Data := ⟨rf, Function.update d.stacks 4 u⟩
  have ha4 : a.stacks 4 = u := by simp [a]
  have ha7 : a.stacks 7 = e.bits := by simpa [a, Function.update_of_ne (by decide : (7 : Fin 16) ≠ 4)]
  have ha : PowerCalls.Valid powPorts a := by
    refine ⟨?_, ?_⟩
    · change Function.update d.stacks 4 u 5 = []
      simpa [Function.update_of_ne (by decide : (5 : Fin 16) ≠ 4)] using h5
    · intro i
      have hn : (work 7 (by decide) i) ≠ (4 : Fin 16) :=
        Fin.ne_of_val_ne (by change 8+i.val ≠ 4; omega)
      change Function.update d.stacks 4 u (work 7 (by decide) i) = []
      rw [Function.update_of_ne hn]
      exact hwork _ (by change 8 ≤ 8+i.val; omega)
  obtain ⟨t', rf', v, ht', hv, hvl, hvc⟩ := PowerCalls.powerAt_spec _ a ha
  change Eval _ t' a ⟨rf', Function.update a.stacks 5 v⟩ at ht'
  change toNat v = toNat (a.stacks 4) ^ toNat (a.stacks 7) at hv
  change v.length ≤ 1 + toNat (a.stacks 7)*(a.stacks 4).length at hvl
  change t' ≤ PowerPrograms.runtimeBound (a.stacks 4) (a.stacks 7) + 9*(a.stacks 7).length+8 at hvc
  rw [ha4, ha7, ArithmeticExpressionSupport.bits_value] at hv hvl
  rw [ha4, ha7] at hvc
  refine ⟨t+t',rf',u,v,ht.seq ht',hu,hv,hlen,hvl,?_⟩
  change t ≤ 100*((d.stacks 3).length+2)^2 at hcost
  omega

end Sudoku.Frontier.DigitParamRootArithmetic

import Sudoku.Digits.Parameters.RootIter
import Sudoku.Digits.Parameters.RootTrial
import Sudoku.Digits.Parameters.RootFrame

/-! Computing the exact integer root on a fixed Boolean-stack machine. One
counted increment trial is run per unit of the binary input. All scratch
tapes and registers are restored to the clean terminal convention. -/

namespace Sudoku.Frontier.DigitParamRoot

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open BinaryArithmetic (toNat)
open DigitParamRootFrame (frame)
open DigitParamRootIter (Invariant ports)

abbrev command (p : ℕ) : Cmd 8 16 :=
  .seq (DigitParamRootFrame.initCmd p)
    (.seq (CounterForPrograms.forCmd ports DigitParamRootTrial.command) DigitParamRootFrame.finish)

def program (p : ℕ) := compiled (command p) (0 : Fin 16) 3

def coeff (p : ℕ) : ℕ := 4 * DigitParamRootCost.coeff p + 4*p.bits.length + 60
def bound (p : ℕ) (xs : List Bool) : ℕ :=
  coeff p * (toNat xs + xs.length + 2)^3

private theorem combined_cost (C E n L : ℕ) :
    (7*L+7+2*E) + (n*C*(L+2*n+2)^2 + (n+1)*(16*L+16) +
      (2*(L+L+E)+22)) + 1 ≤ (4*C+4*E+60)*(n+L+2)^3 := by
  let B := n+L+2
  have hp : 1 ≤ B := by dsimp [B]; omega
  have hn : n+1 ≤ B := by dsimp [B]; omega
  have hL : L+1 ≤ B := by dsimp [B]; omega
  have hA : L+2*n+2 ≤ 2*B := by dsimp [B]; omega
  have w : n*C*(L+2*n+2)^2 ≤ 4*C*B^3 := by
    calc _ ≤ B*C*(2*B)^2 := by gcongr; omega
         _ = _ := by ring
  have q : (n+1)*(16*L+16) ≤ 16*B^2 := by
    calc _ ≤ B*(16*B) := by gcongr; omega
         _ = _ := by ring
  have h23 : B^2 ≤ B^3 := Nat.pow_le_pow_right hp (by decide)
  have h13 : B ≤ B^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have h03 : 1 ≤ B^3 := one_le_pow₀ hp
  have hE : E ≤ E * B^3 := by simpa using Nat.mul_le_mul_left E h03
  change _ ≤ (4*C+4*E+60)*B^3
  nlinarith only [w, q, h23, h13, h03, hE, hL]

private theorem initial_inv (rf : Fin 8 → Bool) (xs : List Bool) (p : ℕ) :
    Invariant p xs 0 ⟨rf, frame xs xs [] [true] p.bits⟩ := by
  refine ⟨rfl, by simp [frame], by change 0 ≤ 0; decide, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  fin_cases j <;> first | rfl | contradiction

private theorem finish_frame (p i : ℕ) (xs : List Bool) {d : DigitParamRootIter.Data}
    (h : Invariant p xs i d) (hs : d.stacks 2 = []) :
    d = ⟨d.regs, frame xs (d.stacks 1) (d.stacks 3) [true] p.bits⟩ := by
  cases d with
  | mk regs tapes =>
    apply congrArg (StructuredProgram.State.mk regs)
    funext j
    fin_cases j <;> first
      | exact h.input
      | exact hs
      | exact h.four
      | exact h.five
      | exact h.one
      | exact h.exponent
      | rfl
      | exact h.work _ (by decide)

/-- The output word may be padded. Its value is the exact floor root. -/
theorem correct (p : ℕ) (hp : 0 < p) (xs : List Bool) :
    ∃ word, toNat word = Nat.nthRoot p (toNat xs) ∧
      word.length ≤ 2*toNat xs+1 ∧
      RunsIn (program p) (bound p xs) (initial (program p) xs) (terminal (program p) word) := by
  obtain ⟨rf, hinit⟩ := DigitParamRootFrame.initialize_eval p xs
  obtain ⟨t,d,hloop,hI,hw,hs,ht⟩ :=
    DigitParamRootIter.run p (DigitParamRootCost.coeff p) hp DigitParamRootTrial.command
      (DigitParamRootTrial.trial_eval p)
      xs ⟨rf,frame xs xs [] [true] p.bits⟩ (initial_inv rf xs p) rfl rfl
  have hf := DigitParamRootFrame.finish_eval d.regs xs (d.stacks 1) (d.stacks 3) p
  rw [← finish_frame p _ xs hI hs] at hf
  rw [hw] at hf
  have hrun := hinit.seq (hloop.seq hf)
  have hrle : Nat.nthRoot p (toNat xs) ≤ toNat xs :=
    (Nat.le_self_pow hp.ne' _).trans (Nat.pow_nthRoot_le (Or.inl hp.ne'))
  refine ⟨d.stacks 3, hI.root.trans (min_eq_right hrle), by have := hI.width; omega, ?_⟩
  refine ⟨_, ?_, compiled_io_trace 0 3 hrun⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right ht _) _) _).trans (combined_cost _ _ _ _)

end Sudoku.Frontier.DigitParamRoot

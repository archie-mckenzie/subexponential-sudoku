import OAI.Algorithms.SubexponentialSAT.PowerPrograms
import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport
import OAI.Algorithms.SubexponentialSAT.RegisterResetProgram

/-! A fixed exponent is written by instructions before running the checked
binary power program. Both input ports and all registers are cleared on exit. -/

namespace Sudoku.Frontier.DigitParamScalePower

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open ArithmeticExpressionSupport (pushWord pushWord_eval bits_value)
open BinaryArithmetic (toNat)

private abbrev clear (s : Fin 9) : Cmd 8 9 := .call (StackRoutines.clearProgram s 0 1)
private def cleared (s : Fin 9) (d : PowerPrograms.Data) : PowerPrograms.Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks s []⟩

private theorem clear_eval (s : Fin 9) (d : PowerPrograms.Data) :
    Eval (clear s) (2 * (d.stacks s).length + 3) d (cleared s d) :=
  .call _ (ListRegisterProgram.clear_run s 0 1 d.regs d.stacks)

def command (k : ℕ) : Cmd 8 9 := .seq (pushWord 1 k.bits)
  (.seq PowerPrograms.command (.seq (clear 0) (.seq (clear 1) RegisterResetProgram.all)))

def program (k : ℕ) := compiled (command k) (0 : Fin 9) 2

def coeff (k : ℕ) : ℕ :=
  k*50*(k+3) + (k+1)*(16*k.bits.length+16) + 4*k.bits.length+32

private theorem total_le (k L : ℕ) :
    2*k.bits.length + (k*(50*(L+1)*(2+(k+1)*L))+(k+1)*(16*k.bits.length+16)+2) +
      (2*L+3) + (2*k.bits.length+3) + 8 + 1 ≤ coeff k * (L+1)^2 := by
  have hp : 1 ≤ (L+1)^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos L) 2)
  have hL : L ≤ (L+1)^2 := (Nat.le_succ L).trans (Nat.le_self_pow (by decide) (L+1))
  have hc : 2+(k+1)*L ≤ (k+3)*(L+1) := by nlinarith
  have hm := Nat.mul_le_mul_left (k*(50*(L+1))) hc
  have hq := Nat.mul_le_mul_left ((k+1)*(16*k.bits.length+16)+4*k.bits.length+28) hp
  unfold coeff
  nlinarith only [hm, hq, hL, hp]

/-- The input can be arbitrarily zero padded. The trace includes the encoding
of the exponent, multiplication, clearing both binary words and resetting registers. -/
theorem correct (k : ℕ) (xs : List Bool) :
    ∃ ys, toNat ys = toNat xs ^ k ∧ ys.length ≤ 1+k*xs.length ∧
      RunsIn (program k) (coeff k * (xs.length+1)^2)
        (initial (program k) xs) (terminal (program k) ys) := by
  let a : PowerPrograms.Data := StructuredProgram.ioState 0 xs
  obtain ⟨r, hinit⟩ := pushWord_eval (1 : Fin 9) k.bits a
  have hstart : (⟨r, Function.update a.stacks 1 (k.bits ++ a.stacks 1)⟩ : PowerPrograms.Data) =
      PowerPrograms.state r xs k.bits [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  rw [hstart] at hinit
  obtain ⟨t,d,he,hi,_,hlen,h8,ht⟩ := PowerPrograms.command_eval r xs k.bits
  obtain ⟨hb,hv,hl,hw⟩ := hi
  have h0 := clear_eval 0 d
  have h1 := clear_eval 1 (cleared 0 d)
  have hr := RegisterResetProgram.all_eval (cleared 1 (cleared 0 d))
  have hout : RegisterResetProgram.zeroed (cleared 1 (cleared 0 d)) =
      StructuredProgram.ioState 2 (d.stacks 2) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [cleared, h8, hw]
  rw [hout] at hr
  have hrun := compiled_io_trace 0 2 (hinit.seq (he.seq (h0.seq (h1.seq hr))))
  rw [bits_value] at hv hl
  refine ⟨d.stacks 2, hv, hl, _, ?_, hrun⟩
  rw [hb]
  change _ + (_ + (_ + ((2 * (Function.update d.stacks (0 : Fin 9) [] 1).length + 3) + 8))) + 1 ≤ _
  simp only [Function.update_of_ne (by decide : (1 : Fin 9) ≠ 0), hlen]
  simp only [PowerPrograms.workBound, PowerPrograms.callbackBound, bits_value] at ht
  exact (by omega : _ ≤ 2*k.bits.length +
    (k*(50*(xs.length+1)*(2+(k+1)*xs.length))+(k+1)*(16*k.bits.length+16)+2) +
      (2*xs.length+3) + (2*k.bits.length+3) + 8 + 1).trans (total_le k xs.length)

end Sudoku.Frontier.DigitParamScalePower

import Sudoku.Digits.Parameters.ScaleHalf
import Sudoku.Digits.Parameters.ScaleLift
import Sudoku.Digits.Parameters.ScalePower
import Sudoku.Offset.ParamBankCore
import Sudoku.Digits.Containers.UnarySpec
import Sudoku.Offset.PackedExceptionSchedule

/-! A finite word program for the offset schedule. The bank adds sixteen,
computes the half logarithm with padded binary arithmetic and derives the
exact fingerprint and degree parameters of the sparse sweep. -/
namespace Sudoku.Frontier.OffsetPre

open OAI.Algorithms.SubexponentialSAT BitProgram ProgramLinking
open BinaryArithmetic (toNat)
open PackedExceptionSchedule (ell degree)

private def widen (m n : ℕ) (h : m ≤ n) : Fin m ↪ Fin n where
  toFun := Fin.castLE h
  inj' := fun _ _ e => Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)

private abbrev logHalf := liftProgram DigitParamScaleHalf.program (widen 3 8 (by decide))
  (widen 3 16 (by decide))

/-- The power-one stage transfers the output to port two, clearing its workspace. -/
private abbrev transfer := liftProgram (DigitParamScalePower.program 1) id
  (widen 9 16 (by decide))

private theorem time_le {L v : ℕ} (h : v ≤ L) :
    SubexpParameterProgram.logBound L + 4 + DigitParamScalePower.coeff 1 * (v+1)^2 ≤
      (100+DigitParamScalePower.coeff 1) * (L+2)^3 := by
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [SubexpParameterProgram.logBound_eq]
    nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : v+1 ≤ L+2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))

def scaleSource : ParamBankEmbed.ScaleSource (fun n => n.log2 / 2) 1 where
  labels := _
  program := link logHalf transfer
  inputPort := rfl
  outputPort := rfl
  C := 100 + DigitParamScalePower.coeff 1
  D := 3
  run xs := by
    obtain ⟨v,hv,hl,_,ht⟩ := DigitParamScaleHalf.correct xs
    obtain ⟨w,hw,hlen,hc⟩ := DigitParamScalePower.correct 1 v
    have first := DigitParamScale.lift_clean _ (widen 3 8 (by decide)) (widen 3 16 (by decide)) ht
    have second := DigitParamScale.lift_clean _ (Function.Embedding.refl (Fin 8))
      (widen 9 16 (by decide)) hc
    have he := SubexpParameterProgram.link_io_runs logHalf transfer rfl xs v w first second
    exact ⟨w, by rwa [hw,pow_one], by omega, he.mono (time_le hl)⟩

abbrev bank := ParamBankCore.program scaleSource

def bankTime (_n L : ℕ) := ParamBankCore.timeBound 5 scaleSource L

theorem bank_spec : RawUnary.BinarySpec bank ell degree bankTime := by
  refine ⟨rfl, fun input => ?_⟩
  exact ParamBankCore.source_correct scaleSource (show 2*1+3 ≤ 5 by decide)
    (fun n => show (n+16).log2 / 2 = LeafRateDigitSchedule.halfLog n by
      rw [Nat.log2_eq_log_two]; rfl) LeafRateDigitSchedule.halfLog_pos input

theorem bank_poly : ∃ C D : ℕ, ∀ n L, bankTime n L ≤ C*(n+L+16)^D :=
  ParamBankCore.timeBound_poly 5 scaleSource

end Sudoku.Frontier.OffsetPre

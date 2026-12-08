import Sudoku.Digits.Parameters.ScaleLift
import Sudoku.Digits.Parameters.ScaleHalf
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Costs of three successive clean finite word programs. The first stage
shrinks the numerical input to the root routine to at most the original
word length, even when that word contains high zero padding. -/
namespace Sudoku.Frontier.DigitParamScale

open OAI.Algorithms.SubexponentialSAT BitProgram ProgramLinking
open BinaryArithmetic (toNat)

private def widen (m p : ℕ) (h : m ≤ p) : Fin m ↪ Fin p where
  toFun := Fin.castLE h
  inj' := fun _ _ hab => Fin.ext (congrArg (Fin.val : Fin p → ℕ) hab)

private def halfRegs := widen 3 8 (by decide)
private def halfPorts := widen 3 16 (by decide)
private def powerPorts : Fin 9 ↪ Fin 16 :=
  (widen 9 16 (by decide)).trans (Equiv.swap (0 : Fin 16) 3).toEmbedding

private abbrev logHalf := liftProgram DigitParamScaleHalf.program halfRegs halfPorts

abbrev programOf {l m : ℕ} (root : Program 8 16 l) (power : Program 8 9 m) :=
  link (link logHalf root) (liftProgram power id powerPorts)

def combinedCoeff (rootCoeff powerCoeff : ℕ) : ℕ := 100 + 8*rootCoeff + 4*powerCoeff

private theorem combined_time (L v j u cp cq : ℕ) (hv : v ≤ L) (hj : j ≤ L)
    (hu : u ≤ 2*v+1) :
    SubexpParameterProgram.logBound L + 4 + cp * (v+j+2)^3 + cq*(u+1)^2 ≤
      combinedCoeff cp cq * (L+2)^3 := by
  have hbase : v+j+2 ≤ 2*(L+2) := by omega
  have hr : cp*(v+j+2)^3 ≤ 8*cp*(L+2)^3 := by
    calc _ ≤ cp*(2*(L+2))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
         _ = _ := by ring
  have hbase' : u+1 ≤ 2*(L+2) := by omega
  have hp : cq*(u+1)^2 ≤ 4*cq*(L+2)^3 := by
    calc _ ≤ cq*(2*(L+2))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase' _)
         _ = 4*cq*(L+2)^2 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hl : SubexpParameterProgram.logBound L + 4 ≤ 100*(L+2)^3 := by
    rw [SubexpParameterProgram.logBound_eq]
    nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]
  unfold combinedCoeff
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem compose {l m : ℕ} (k : ℕ) (root : Program 8 16 l) (power : Program 8 9 m)
    (hri : root.inputStack = 0) (hro : root.outputStack = 3)
    (hpi : power.inputStack = 0) (cp cq : ℕ)
    (hr : ∀ xs : List Bool, ∃ w, toNat w = Nat.nthRoot (2*k+6) (toNat xs) ∧
      w.length ≤ 2*toNat xs+1 ∧
      RunsIn root (cp * (toNat xs + xs.length + 2)^3) (initial root xs) (terminal root w))
    (hp : ∀ xs : List Bool, ∃ w, toNat w = (toNat xs)^k ∧ w.length ≤ 1+k*xs.length ∧
      RunsIn power (cq * (xs.length+1)^2) (initial power xs) (terminal power w))
    (xs : List Bool) :
    ∃ w, toNat w = (Nat.nthRoot (2*k+6) (Nat.log2 (toNat xs)/2))^k ∧
      w.length ≤ (2*k+2)*(xs.length+1) ∧
      RunsIn (programOf root power) (combinedCoeff cp cq * (xs.length+2)^3)
        (initial (programOf root power) xs) (terminal (programOf root power) w) := by
  obtain ⟨half,hv,hl,hval,ht⟩ := DigitParamScaleHalf.correct xs
  have hhalf := lift_clean DigitParamScaleHalf.program halfRegs halfPorts ht
  obtain ⟨r,hrv,hrl,hrt⟩ := hr half
  obtain ⟨w,hwv,hwl,hwt⟩ := hp r
  have hpow := lift_clean power (Function.Embedding.refl (Fin 8)) powerPorts hwt
  have io₁ : logHalf.outputStack = root.inputStack := by rw [hri]; rfl
  have io₂ : (link logHalf root).outputStack =
      (liftProgram power id powerPorts).inputStack := by
    change root.outputStack = powerPorts power.inputStack
    rw [hro,hpi]
    decide
  have hmid := SubexpParameterProgram.link_io_runs logHalf root io₁ xs half r hhalf hrt
  have hall := SubexpParameterProgram.link_io_runs _ _ io₂ xs r w hmid hpow
  refine ⟨w, by rw [hwv,hrv,hv], ?_, hall.mono (combined_time _ _ _ _ _ _ hval hl hrl)⟩
  have hlim : r.length ≤ 2*xs.length+1 := by omega
  have hm := Nat.mul_le_mul_left k hlim
  nlinarith only [hwl,hm,Nat.zero_le k,Nat.zero_le xs.length]

end Sudoku.Frontier.DigitParamScale

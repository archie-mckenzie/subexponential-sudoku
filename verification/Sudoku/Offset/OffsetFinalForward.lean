import Sudoku.Offset.OffsetFinalTest
import Sudoku.Offset.OffsetFinalRate

/-! A fixed tester accepting masks in ordinary increasing candidate order
can be used on physical records by prepending one stack transfer. -/
namespace Sudoku.Frontier.OffsetFinal
open Filter OAI.Algorithms.SubexponentialSAT BitProgram
open NativeSudokuDecision (answer)
open PackedExceptionSchedule (ell)
open DigitBatch (WordRun HeadTotal HeadRun)
open DigitBatchRate (Majorized)
open SimplexRate (target)

variable {r s l : ℕ}

private theorem fee {T : ℕ → ℕ} (hg : Majorized target (fun b => (T b:ℝ))) :
    Majorized target (fun b => ((100*(b+1)^6+T b:ℕ):ℝ)) := by
  have hp := Majorized.of_nat_polynomial (t := fun b => 100*(b+1)^6)
    nonneg ⟨100,6,fun _ => le_rfl⟩
  simp only [Nat.cast_add]
  simpa only [Nat.cast_add] using hp.add hg nonneg

def Tester.ofForward (p : Program r s l) (T : ℕ → ℕ)
    (hg : Majorized target (fun b => (T b:ℝ)))
    (hs : ∀ b (w : List Bool), w.length = b^6 →
      (4*ell (4*b^4) ≤ 4*b^4 → (FinMaskSelection.decode (b^6) w).card < capacity b) →
      HeadTotal p w (answer b w))
    (ht : ∀ᶠ b : ℕ in atTop, ∀ (w : List Bool), w.length = b^6 →
      (FinMaskSelection.decode (b^6) w).card < capacity b → HeadRun p w (answer b w) (T b:ℝ)) :
    Tester where
  r := _
  s := _
  l := _
  program := BitProgramPipeline.program flipProgram p
  bound b := 100*(b+1)^6+T b
  growth := fee hg
  source b w hw hc := by
    obtain ⟨u,f,hu,hf⟩ := hs b w.reverse (by simpa using hw) hc
    have h : HeadRun p w.reverse (answer b w.reverse) (u:ℝ) := ⟨u,f,hu,hf,le_rfl⟩
    exact (DigitBatch.link_head flipProgram p (flip_run w) h).total
  timed := by
    filter_upwards [ht] with b hb
    intro w hw hc
    have h := hb w.reverse (by simpa using hw) hc
    apply (DigitBatch.link_head flipProgram p (flip_run w) h).mono
    have h₁ : (b:ℝ)^6 ≤ ((b:ℝ)+1)^6 := by gcongr; linarith
    have h₂ : (1:ℝ) ≤ ((b:ℝ)+1)^6 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [DigitBatch.linkBound,hw]
    push_cast
    linarith only [h₁,h₂]

end Sudoku.Frontier.OffsetFinal

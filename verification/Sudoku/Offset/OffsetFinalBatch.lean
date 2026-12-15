import Sudoku.Offset.OffsetFinalTest
import Sudoku.Offset.OffsetPre
import Sudoku.Digits.Recovery.Bound
import Sudoku.Offset.RefinedDecisionCosts

/-! Link the actual generator with a fixed single-record decision program.
The intervening bit code performs a stack transfer to restore the physical
orientation. Each visited mask contributes a fresh run, even for duplicates. -/
namespace Sudoku.Frontier.OffsetFinal
open Filter OAI.Algorithms.SubexponentialSAT BitProgram
open PackedExceptionSchedule (ell)
open NativeSudokuDecision (answer)
open DigitBatch (WordRun HeadRun)
open SimplexRate (target)
open OffsetPre (ell_pos eventually_valid eventually_count_le eventually_nonneg)

abbrev Generator := RefinedRaw.Generator ell target

abbrev batch (g : Generator) (t : Tester) := DigitBatch.program g.program flipProgram t.program

theorem any_correct (b : ℕ) (mask : List Bool) (ws : List (List Bool))
    (hf : SudokuContainerFormulas.decoded b ws = DigitMask.family b (ell (4*b^4)) mask) :
    ws.any (fun w => answer b w.reverse) = answer b mask := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  apply DigitMask.disjunction_iff b _ (ell_pos _) mask ws hf
  intro w _
  exact NativeSudokuDecision.answer_eq_true b w.reverse

set_option maxRecDepth 2048
theorem total (g : Generator) (t : Tester) : DigitRecoveryBound.Total (batch g t) := by
  intro b nb mask hv hl hm
  obtain ⟨ws,n,f,ht,hw,_,hlen,hfam,_⟩ := g.source b nb mask hv hl hm
  obtain ⟨u,a,ha,hout⟩ := DigitBatch.source_total g.program flipProgram t.program
    (SudokuRecoveryInputProgram.context b nb ++ mask) ws id (fun w => answer b w.reverse)
    (b^6) hlen ⟨n,f,ht,hw⟩ (fun w h => (restore (hlen w h)).total)
    (fun w h => t.source b w (hlen w h) (fun hv =>
      (DigitMask.record_bounds b _ (ell_pos _) hv mask ws hfam w h).2))
  exact ⟨u,a,ha,by rw [hout, any_correct b mask ws hfam]; rfl⟩

/-- The cost of a batch includes generation, parsing, restoring orientation,
and all bit instructions of the repeated tests. -/
theorem timed (g : Generator) (t : Tester) :
    ∃ B : ℕ → ℝ, DigitBatchRate.Majorized target B ∧ DigitRecoveryBound.Timed (batch g t) B := by
  obtain ⟨C,A,d,hC,hA,hcost⟩ := t.growth
  let K : ℝ := DigitBatch.overhead g.r g.s 2 2 t.r t.s
  have hK : 0 < K := by unfold K DigitBatch.overhead; positivity
  have hbound := RefinedDecisionCosts.cost 6 6 g.growth eventually_nonneg hK
    (show (0:ℝ) < 256 by norm_num) hC hA d
  refine ⟨_,hbound,?_⟩
  filter_upwards [t.timed, hcost, eventually_valid, eventually_count_le] with b hs hc hv hn
  intro nb mask hnb hl hm
  obtain ⟨ws,n,f,ht,hw,hg,hlen,hfam,hnum⟩ := g.source b nb mask hnb hl hm
  let input := SudokuRecoveryInputProgram.context b nb ++ mask
  let E : ℝ := (6 * (b+1)^6 : ℕ)
  let S := C * ((b:ℝ)+1)^d * Real.exp (A * target b)
  have outer : WordRun g.program input (ProgramEncoding.encodeRecords ws) (g.bound b:ℝ) :=
    ⟨n,f,ht,hw,Nat.cast_le.mpr hg⟩
  have leaf (w) (h : w ∈ ws) : HeadRun t.program w (answer b w.reverse) S := by
    have card := (DigitMask.record_bounds b _ (ell_pos _) hv mask ws hfam w h).2
    exact (hs w (hlen w h) card).mono hc
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨u,a,ha,hout,hwork⟩ := DigitBatch.source_trace g.program flipProgram t.program
    input ws id (fun w => answer b w.reverse) (b^6) (g.bound b:ℝ) E S
    (Nat.cast_nonneg _) hE hS hlen outer (fun w h => restore (hlen w h)) leaf
  refine ⟨u,⟨a,ha,by rw [hout, any_correct b mask ws hfam]; rfl⟩,hwork.trans ?_⟩
  have hi := Nat.cast_le (α := ℝ).mpr (NativeSudokuDecisionExecution.query_length b nb mask hl hm)
  have hN : (ws.length:ℝ) ≤ Real.exp (256 * target b) :=
    (Nat.cast_le (α := ℝ).mpr (by simpa only [hv, ↓reduceIte] using hnum)).trans hn
  have hp : 0 ≤ 1 + ((b^6:ℕ):ℝ) + E + S := by positivity
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hi) (mul_le_mul_of_nonneg_right (add_le_add hN le_rfl) hp))
    hK.le

end Sudoku.Frontier.OffsetFinal

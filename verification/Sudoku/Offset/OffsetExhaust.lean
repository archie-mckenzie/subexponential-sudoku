import Sudoku.Offset.OffsetExhaustCoverage
import Sudoku.Offset.OffsetExhaustSubset
import Sudoku.Offset.OffsetPreThin

/-! Exhaustive feasibility on all candidate masks, without a sparsity or size
hypothesis. Enumerate strings of b⁴ digits in base b⁶ + 1. Each digit names
a candidate or a spare position. Check that the selected set is allowed and
covers every requirement exactly once. Repetition and padding are harmless. -/
namespace Sudoku.Frontier.Offset.Exhaust
open OffsetPre SimplexSweepBranch NativeSudokuDecision

def count (b : ℕ) := (b^6+1)^(b^4)

def trial (b : ℕ) (w : Bits) (n : ℕ) : Bool :=
  let A := picks b (b^4) n
  decide (A ⊆ start b w) && decide (covered A)

/-- A solution has exactly one placement per cell, so some trial selects
its graph. Conversely, every successful trial is itself an exact cover. -/
theorem answer_iff_trial (b : ℕ) (w : Bits) :
    answer b w = true ↔ ∃ n : Fin (count b), trial b w n.val = true := by
  simp only [OffsetPre.answer_iff, trial, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f,hf,sub⟩
    have size : (candidateSet f).card ≤ b^4 := by rw [candidateSet_card, card_cell]
    obtain ⟨n,hn⟩ := picks_surjective _ size
    refine ⟨n, ?_⟩
    rw [hn]
    exact ⟨sub, ((candidateSet_isExactCover_iff _ _).mpr hf).2⟩
  · rintro ⟨n,sub,only⟩
    let A := picks b (b^4) n.val
    have he : IsExactCover (DigitMask.blank b) A := by
      refine ⟨?_, only⟩
      intro p _
      rw [mem_compatibleCandidates]
      simp [Compatible, DigitMask.blank]
    exact ⟨completionOfCover _ A he, completionOfCover_isSolution _ A he,
      by rw [candidateSet_completionOfCover]; exact sub⟩

/-- One fixed program for every mask, including the empty mask at b = 0.
Its runtime is polynomial in the input, the side and the enumeration count. -/
theorem fast {ι : Type} {B b : ι → ℕ} {x w : ι → Bits}
    (hb : Fast B x (fun i => unary (b i))) (hw : Fast B x w)
    (hl : ∀ i, (w i).length = b i ^ 6)
    (hs : Small B (fun i => count (b i))) :
    Fast B x (fun i => [NativeSudokuDecision.answer (b i) (w i)]) := by
  let π := fun j : Σ i, Fin (count (b i)) => j.1
  have n : Fast B x (fun i => unary (count (b i))) :=
    ((hb.pow 6).add (.const hb.1 (unary 1))).powVar (hb.pow 4) hs
  have env := indexed_input n
  have side := env.fst.trans (hb.reindex π)
  have given : Fast B x (fun i => emit (start (b i) (w i))) :=
    hw.congr fun i => (emit_start (hl i)).symm
  have allowed := env.fst.trans (given.reindex π)
  let A := fun j : Σ i, Fin (count (b i)) => picks (b j.1) (b j.1 ^ 4) j.2.val
  have chosen := fast_picks (b := b ∘ π) (n := fun j => b j.1 ^ 4)
    (t := fun j => j.2.val) side (side.pow 4) env.snd (hs.reindex π)
  have sub := fast_subset (b := b ∘ π) (A := A)
    (W := fun j => start (b j.1) (w j.1)) side chosen allowed
  have unique := fast_covered (b := b ∘ π) (A := A) side chosen
  let f i (j : Fin (count (b i))) := trial (b i) (w i) j.val
  apply (Fast.anyFin f n (sub.boolAnd unique)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (answer_iff_trial _ _).symm

end Sudoku.Frontier.Offset.Exhaust

import Sudoku.Offset.OffsetPreHeavy
import Sudoku.Offset.OffsetPreSparse

/-! An arithmetic enumeration of all guesses. A spare digit pads short
sequences. The only use of a numbering of an arbitrary witness set is
inside the completeness proof. -/
namespace Sudoku.Frontier.OffsetPre

open Finset InputIndices SimplexSweepBranch SimplexSweep
open Offset
variable {b k n : ℕ}

def picks (b n t : ℕ) : Mask b :=
  univ.filter fun p => ∃ j : Fin n,
    t / (b^6+1)^j.val % (b^6+1) = (candidateEquiv b p).val

theorem picks_iff (t : ℕ) (p : Candidate b) : p ∈ picks b n t ↔
    ∃ j : Fin n, t / (b^6+1)^j.val % (b^6+1) = (candidateEquiv b p).val := by
  simp only [picks, mem_filter, mem_univ, true_and]

theorem picks_surjective (W : Mask b) (h : W.card ≤ n) :
    ∃ t : Fin ((b^6+1)^n), picks b n t.val = W := by
  let e := Fintype.equivFin W
  have count : Fintype.card W ≤ n := (Fintype.card_coe W).le.trans h
  let code (j : Fin n) : Fin (b^6+1) :=
    if hv : j.val < Fintype.card W then
      (candidateEquiv b (e.symm ⟨j.val,hv⟩).val).castSucc
    else Fin.last _
  let t := finFunctionFinEquiv code
  have digit (j : Fin n) : t.val / (b^6+1)^j.val % (b^6+1) = (code j).val := by
    change ((finFunctionFinEquiv.symm t) j).val = _
    rw [show t = finFunctionFinEquiv code from rfl, Equiv.symm_apply_apply]
  refine ⟨t, ?_⟩
  ext p
  rw [picks_iff]
  constructor
  · rintro ⟨j,hj⟩
    rw [digit] at hj
    by_cases hv : j.val < Fintype.card W
    · rw [show code j = _ from dite_eq_left hv] at hj
      have eq : (e.symm ⟨j.val,hv⟩).val = p := (candidateEquiv b).injective (Fin.ext hj)
      exact eq ▸ (e.symm ⟨j.val,hv⟩).property
    · have he : code j = Fin.last _ := dite_eq_right hv
      rw [he,Fin.val_last] at hj
      exact ((candidateEquiv b p).isLt.ne hj.symm).elim
  · intro hp
    let i := e ⟨p,hp⟩
    refine ⟨i.castLE count, ?_⟩
    rw [digit]
    have hv : (i.castLE count).val < Fintype.card W := i.isLt
    simp only [code, dite_eq_left hv, Fin.val_castLE, Fin.eta, i, Equiv.symm_apply_apply,
      Fin.val_castSucc]

/-- Numbering the complete bitmap in exactly the orientation used by
the native decision program. -/
def emit (A : Mask b) : Bits :=
  (List.finRange (b^6)).map fun i => decide ((candidateEquiv b).symm i ∈ A)

@[simp] theorem emit_length (A : Mask b) : (emit A).length = b^6 := by simp [emit]

theorem mem_start {w : Bits} (hw : w.length = b^6) (p : Candidate b) :
    p ∈ start b w ↔ w[(candidateEquiv b p).val]?.getD false = true := by
  have hv : (candidateEquiv b p).val < w.length := (candidateEquiv b p).isLt.trans_eq hw.symm
  rw [start, mem_placements, FinMaskSelection.mem_decode,
    RecoveryProgramMask.mem_selected_at _ _ hv, List.getElem?_eq_getElem hv]
  rfl

@[simp] theorem start_emit (A : Mask b) : start b (emit A) = A := by
  ext p
  rw [mem_start (emit_length A)]
  have h : (candidateEquiv b p).val < (emit A).length := by
    rw [emit_length]
    exact (candidateEquiv b p).isLt
  rw [List.getElem?_eq_getElem h]
  simp only [emit, List.getElem_map, List.getElem_finRange,
    Option.getD_some, decide_eq_true_eq]
  change (candidateEquiv b).symm (candidateEquiv b p) ∈ A ↔ p ∈ A
  rw [Equiv.symm_apply_apply]

theorem emit_start {w : Bits} (hw : w.length = b^6) : emit (start b w) = w := by
  apply List.ext_getElem ((emit_length _).trans hw.symm)
  intro i _ hi
  simp only [emit,List.getElem_map,List.getElem_finRange]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,mem_start hw,Equiv.apply_symm_apply]
  simp [List.getElem?_eq_getElem hi]

def width (b : ℕ) := 4 * normalFuel b
def choices (b : ℕ) := (b^6+1) ^ width b
def splitMask (b : ℕ) (w : Bits) (t : ℕ) : Mask b :=
  thin (limit b) (start b w) (picks b (width b) t)

theorem choices_eq (hs : scheduled b) : choices b = treeCap b ^ 4 := by
  rw [choices, width, Nat.mul_comm 4, pow_mul, treeCap, depth, ite_eq_left hs]

theorem answer_iff (b : ℕ) (w : Bits) :
    NativeSudokuDecision.answer b w = true ↔ feasible (start b w) :=
  (NativeSudokuDecision.answer_eq_true b w).trans (cover_iff _)

theorem choices_iff (hs : scheduled b) {w : Bits}
    (small : (FinMaskSelection.decode (b^6) w).card < OffsetFinal.capacity b) :
    NativeSudokuDecision.answer b w = true ↔ ∃ t : Fin (choices b),
      NativeSudokuDecision.answer b (emit (splitMask b w t.val)) = true := by
  simp only [answer_iff, start_emit]
  constructor
  · rintro ⟨f,hf,sub⟩
    have size : (start b w).card ≤ limit b * normalFuel b := by
      rw [start, card_placements]
      exact small.le.trans hs.2
    have hk : 0 < limit b := pow_pos (Nat.succ_pos _) _
    obtain ⟨W,hW,chosen⟩ := thin_preserves hk size f hf sub
    obtain ⟨t,ht⟩ := picks_surjective W hW
    refine ⟨t,f,hf,?_⟩
    unfold splitMask width
    rw [ht]
    exact chosen
  · rintro ⟨t,f,hf,sub⟩
    exact ⟨f,hf,sub.trans (thin_subset ..)⟩

end Sudoku.Frontier.OffsetPre

import Sudoku.Offset.OffsetVec
import Sudoku.SudokuInputIndices

/-! The first rows hold the actual board and the additional rows hold the
dummy targets. Both use their own natural order. -/
namespace Sudoku.Frontier.Offset.Layout
open InputIndices
variable {b p t n : ℕ}

def idx (b p : ℕ) : Cell b ⊕ Fin p ≃ Fin (b^4+p) :=
  (Equiv.sumCongr (cellEquiv b) (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem idx_cell (c : Cell b) : (idx b p (.inl c)).val = (cellEquiv b c).val := by
  simp [idx]

@[simp] theorem idx_pad (k : Fin p) : (idx b p (.inr k)).val = b^4 + k.val := by
  simp [idx]

private theorem finList (t p : ℕ) :
    List.finRange (t+p) = (List.finRange t).map (Fin.castAdd p) ++
      (List.finRange p).map (Fin.natAdd t) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  by_cases h : i < t
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
    simp
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h), List.getElem_map]
    simp [Nat.add_sub_of_le (Nat.le_of_not_gt h)]

theorem vecIdx (f : Cell b ⊕ Fin p → Bits) :
    vec (b^4+p) (fun j => f ((idx b p).symm j)) =
    vec (b^4) (fun j => f (.inl ((cellEquiv b).symm j))) ++ vec p (fun j => f (.inr j)) := by
  unfold vec
  rw [finList,List.flatMap_append,List.flatMap_map,List.flatMap_map]
  simp [idx]

variable {ι : Type} {T b' p' m : ι → ℕ} {x : ι → Bits}

theorem join (f : ∀ i, Cell (b' i) ⊕ Fin (p' i) → Bits)
    (a : Fast T x (fun i => vec (b' i^4) (fun j => f i (.inl ((cellEquiv (b' i)).symm j)))))
    (c : Fast T x (fun i => vec (p' i) (fun j => f i (.inr j)))) :
    Fast T x (fun i => vec (b' i^4+p' i) (fun j => f i ((idx (b' i) (p' i)).symm j))) :=
  (a.cat c).congr fun _ => (vecIdx _).symm

theorem row (hm : Fast T x (fun i => unary (m i))) :
    Fast (fun j : Σ i, Fin (m i) => T j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => pair (x j.1) (unary j.2.val)) := by
  let I := Σ i, Fin (m i)
  have u : Small (fun j : I => T j.1) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hm.small.reindex (fun j : I => j.1)).mono fun j => j.2.isLt.le
  exact Fast.refl ((hm.1.reindex (fun j : I => j.1)).pair u)

theorem mapVec {f g : ∀ i, Fin (m i) → Bits} (hm : Fast T x (fun i => unary (m i)))
    (hf : Fast T x (fun i => vec (m i) (f i)))
    (step : Fast (fun j : Σ i, Fin (m i) => T j.1)
      (fun j => pair (x j.1) (f j.1 j.2)) (fun j => g j.1 j.2)) :
    Fast T x (fun i => vec (m i) (g i)) := by
  apply Fast.vec g hm
  have h := row hm
  let I := Σ i, Fin (m i)
  have z := h.fst.trans (hf.reindex (fun j : I => j.1))
  exact (h.fst.pair (z.get (j := fun k : I => k.2) h.snd)).trans step

end Sudoku.Frontier.Offset.Layout

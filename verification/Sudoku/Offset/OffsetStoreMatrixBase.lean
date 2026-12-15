import Sudoku.Offset.OffsetStoreBase
import Sudoku.Offset.OffsetRankFast
import Sudoku.Offset.OffsetLeafBase

/-! A matrix is tabulated with a varying number of choices per row.
An original row enumerates only the options of the one site it reads.
An auxiliary row is constant across assignments and is stored once. -/
namespace Sudoku.Frontier.Offset.Runner.Panel
open SimplexCall Leaf
noncomputable section
variable {W : Pool} {I A K : Type} [Fintype I] [Fintype A]

abbrev count (site : I → W.X) : I ⊕ A → ℕ :=
  Sum.elim (fun r => Fintype.card (W.OptionAt (site r))) (fun _ => 1)

def assign (eo : Options W) (site : I → W.X) :
    (r : I ⊕ A) → Fin (count site r) → Pick W
  | .inl r, j => single W (site r) (eo (site r) j)
  | .inr _, _ => W.base

def index (eo : Options W) (site : I → W.X) (a : Pick W) :
    (r : I ⊕ A) → Fin (count site r)
  | .inl r => (eo (site r)).symm (a (site r))
  | .inr _ => ⟨0,Nat.zero_lt_one⟩

omit [Fintype I] [Fintype A] in
theorem choice_index (eo : Options W) (site : I → W.X) (a : Pick W) (r : I ⊕ A) :
    choice eo site a r = (index eo site a r).val := by cases r <;> rfl

omit [Fintype I] [Fintype A] in
theorem choice_assign (eo : Options W) (site : I → W.X) (r : I ⊕ A)
    (j : Fin (count site r)) : choice eo site (assign eo site r j) r = j.val := by
  cases r with
  | inl r =>
    change ((eo (site r)).symm (single W (site r) (eo (site r) j) (site r))).val = _
    rw [single_apply]
    exact congrArg Fin.val ((eo (site r)).symm_apply_apply j)
  | inr r =>
    have hj : j.val < 1 := j.isLt
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm

theorem sum_rank (ei : Order I) (ea : Order A) (r : I ⊕ A) :
    sumRank ei ea r = ((Rank.sum ei ea).symm r).val := by cases r <;> rfl

theorem sum_encode (ei : Order I) (ea : Order A) (r : Fin (Fintype.card (I ⊕ A))) :
    sumRank ei ea (Rank.sum ei ea r) = r.val := by rw [sum_rank, Equiv.symm_apply_apply]

def table (rep : K → Bits) (eo : Options W) (ei : Order I) (ea : Order A)
    (site : I → W.X) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K) : Bits :=
  let e := Rank.sum ei ea
  let n := Fintype.card (I ⊕ A)
  pair (unary (Fintype.card A)) (vec n fun r => vec (count site (e r)) fun j =>
    vec n fun c => rep (M (assign eo site (e r) j) (e r) (e c)))

omit [Fintype I] [Fintype A] in
theorem fixed [CommRing K] {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K}
    (eo : Options W) (site : I → W.X) (h : Reads site M)
    (a : Pick W) (r : I ⊕ A) :
    M (assign eo site r (index eo site a r)) r = M a r := by
  cases r with
  | inl r =>
    apply h.row
    simp only [assign, index, Equiv.apply_symm_apply, single_apply]
  | inr r => apply h.extra

end
end Sudoku.Frontier.Offset.Runner.Panel

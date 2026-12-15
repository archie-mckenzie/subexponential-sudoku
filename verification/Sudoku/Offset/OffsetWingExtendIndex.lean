import Sudoku.Offset.OffsetLeafPull
import Sudoku.Offset.OffsetRankSub
import Sudoku.Offset.OffsetBorderAux

/-! Reassociate the two borders for a matrix query. The stored rank
is unchanged, and a direction introduced here needs no site choice. -/
namespace Sudoku.Frontier.Offset.Wing.ExtendIndex
open SimplexCall Leaf
noncomputable section

variable {I A D : Type} [Fintype I] [Fintype A] [Fintype D] [DecidableEq D]
  {W : Pool}

theorem pos (ei : Order I) (ea : Order A) (ed : Order D) (s : Finset D)
    (z : I ⊕ (A ⊕ ↥s)) :
    sumRank ei (Border.aux ea ed s) z =
    ((Rank.sum (Rank.sum ei ea) (Rank.sub ed s)).symm
      ((Equiv.sumAssoc I A ↥s).symm z)).val := by
  rcases z with i | a | d
  · rfl
  · rfl
  · change Fintype.card I + (Fintype.card A + _) = Fintype.card (I ⊕ A) + _
    rw [Fintype.card_sum, Nat.add_assoc]

omit [Fintype I] [Fintype A] in
theorem digit (eo : Options W) (site : I → W.X) (a : Pick W)
    {L : Type} (z : I ⊕ (A ⊕ L)) :
    choice eo site a z =
    Sum.elim (choice eo site a) (fun _ => 0) ((Equiv.sumAssoc I A L).symm z) := by
  rcases z with i | b | l <;> rfl

section
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)]
  {r : Scalar B x K} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)}
  {site : ∀ i, I i → (W i).X}
  {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}

theorem digit_bound (d : MatrixData r eo ei ea site M) (π : κ → ι)
    (a : ∀ j, Pick (W (π j))) {L : κ → Type} (z : ∀ j, I (π j) ⊕ L j) :
    Small (B ∘ π) (fun j => (unary (choice (eo (π j)) (site (π j)) (a j) (z j))).length) := by
  obtain ⟨k,hk⟩ := d.entry.1
  refine ⟨k,fun j => ?_⟩
  change (unary (choice (eo (π j)) (site (π j)) (a j) (z j))).length ≤ _
  cases z j with
  | inl u =>
    have h := hk ⟨π j, a j, .inl u, .inl u⟩
    simp only [pair_length, Function.comp_apply, choice, Sum.elim_inl] at h ⊢
    omega
  | inr v => exact Nat.zero_le _

theorem pos_bound (π : κ → ι)
    (ei : ∀ i, Order (I i)) (ea : ∀ i, Order (A i))
    (h : Fast B x (fun i => unary (Fintype.card (I i ⊕ A i))))
    (z : ∀ j, I (π j) ⊕ A (π j)) :
    Small (B ∘ π) (fun j => (unary (sumRank (ei (π j)) (ea (π j)) (z j))).length) := by
  apply (h.small.reindex π).mono
  intro j
  rw [unary_length]
  exact ((Rank.sum_rank (ei (π j)) (ea (π j)) (z j)).symm.le).trans (Fin.isLt _).le
end

end
end Sudoku.Frontier.Offset.Wing.ExtendIndex

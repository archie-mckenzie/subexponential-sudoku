import Sudoku.Offset.SimplexRateRouting

/-! The marker positions depend only on the dimensions. Complementing every
bit pairs primary weights to the word length. The secondary sum is over all
ordered pairs of codes and offsets, with a fixed number of copies per pair. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset SimplexOffset SimplexOffsetBits
open SimplexRateRoot SimplexSize

private def flip {v : ℕ} : Equiv.Perm (Word v) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; exact Bool.not_not _
  right_inv x := by funext i; exact Bool.not_not _

private theorem flip_wt {v : ℕ} (x : Word v) : wt x + wt (flip x) = v := by
  simpa [wt,flip] using
    (card_filter_add_card_filter_not (s := univ) (fun i => x i = true))

private theorem sum_wt {A : Type} [Fintype A] (v k t : ℕ) :
    (∑ z : Slot A v k t, wt z.1.1.1) = Fintype.card (Slot A v k t) * v / 2 := by
  let e : Equiv.Perm (Slot A v k t) :=
    ((flip.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)
  let f := fun z : Slot A v k t => wt z.1.1.1
  have eq : (∑ z, f z) + (∑ z, f z) = Fintype.card (Slot A v k t) * v := by
    calc
      _ = (∑ z, f z) + (∑ z, f (e z)) := by rw [Equiv.sum_comp e f]
      _ = ∑ _ : Slot A v k t, v := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun z _ => flip_wt z.1.1.1)
      _ = _ := by rw [sum_const,card_univ,smul_eq_mul]
  rw [← eq, ← Nat.mul_two, Nat.mul_div_cancel _ (by decide)]

private theorem sum_index (k : ℕ) : (∑ j : Fin k, j.val) = k*(k-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

private theorem sum_phase (k t : ℕ) :
    (∑ z : (Fin k × Fin k) × Fin t, phase k z.1.1.val z.1.2.val) =
      t * (2 * (k*(k-1)/2)) * (k*(k-1)/2 + k*k) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [phase, ← mul_sum, sum_add_distrib, sum_index, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, ← sum_mul]
  ring

variable {c k b : ℕ} {d : Layout c k b} {E : Finset (Candidate b)}

private theorem code_card (c k : ℕ) :
    Fintype.card (Word (u k) × Aux c k) = K c k := slot_card c k (u k)

theorem primary_sum (prep : d.Prepared E) :
    (∑ i, d.primary i) = M c k b * u k / 2 := by
  let e := Equiv.ofBijective d.f ⟨d.f.injective,prep.full⟩
  refine (Equiv.sum_comp e (fun z => wt z.1.1.1)).trans ?_
  rw [sum_wt]
  unfold Slot
  rw [Fintype.card_prod, Fintype.card_prod, code_card, Fintype.card_fin,
    Fintype.card_fin, M, sq]

theorem secondary_sum (prep : d.Prepared E) :
    (2 * ∑ i, d.secondary i) =
      2 * (B c k b * (2 * (K c k*(K c k-1)/2)) * (K c k*(K c k-1)/2 + K c k*K c k)) := by
  let e := Equiv.ofBijective d.f ⟨d.f.injective,prep.full⟩
  let w := Equiv.ofBijective d.code ((Fintype.bijective_iff_injective_and_card d.code).mpr
    ⟨d.code.injective, (code_card c k).trans (Fintype.card_fin _).symm⟩)
  let q := e.trans ((w.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  exact congrArg (2 * ·) ((Equiv.sum_comp q (fun z => phase (K c k) z.1.1.val z.1.2.val)).trans
    (sum_phase _ _))

end Sudoku.Frontier.OffsetModuli

import Sudoku.Offset.SimplexOffsetNative

/-! Finite bounds for both integer markers in rectangular packet routing. -/
namespace Sudoku.Frontier.SimplexOffset.Routing

open Finset Polynomial SimplexOffsetBits CauchyJoin ThirdDigitJoin
open SimplexTaperRecovery (padded mass)
open scoped Classical
noncomputable section

variable {T A : Type} {u K B H : ℕ} (d : Routing T A u K B H)

theorem primary_bound (i : T) : d.primary i ≤ u := by
  unfold primary Function.comp Buckets.hamming wt
  exact (card_le_univ _).trans (Fintype.card_fin u).le

theorem secondary_bound (i : T) : d.secondary i ≤ 4 * K ^ 2 := by
  let g := d.code (d.f i).1.1
  let j := (d.f i).1.2
  change 2 * g.val * (j.val + K) ≤ _
  calc
    _ ≤ 2 * K * (K + K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ g.isLt.le) (Nat.add_le_add_right j.isLt.le _)
    _ = _ := by ring

theorem row_bound (r : SimplexOffsetPacking.Request d.owners) :
    d.layout.rowDegree r ≤ 5 * K ^ 2 := by
  let g := d.code (d.f r.1).1.1
  let o := (d.packet r).2.1
  change g.val ^ 2 + 2 * g.val * o.val ≤ _
  calc
    _ ≤ K^2 + 2 * K * (2 * K) := Nat.add_le_add (Nat.pow_le_pow_left g.isLt.le _)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ g.isLt.le) o.isLt.le)
    _ = _ := by ring

theorem shift_bound (p : SimplexOffsetPacking.Packet (Word u) K H) (q : Fin K × Fin B) :
    d.layout.payloadDegree p q ≤ 4 * K ^ 2 := by
  let o := p.2.1
  let j := q.1
  change (j.val + K - o.val)^2 + (o.val - (j.val + K))^2 ≤ _
  have ha := j.isLt
  have hb := o.isLt
  rw [show 4 * K ^ 2 = (2 * K)^2 by ring]
  rcases le_total (j.val + K) o.val with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact Nat.pow_le_pow_left (by omega) _
  · rw [Nat.sub_eq_zero_of_le h, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact Nat.pow_le_pow_left (by omega) _

theorem payload_bound (p : SimplexOffsetPacking.Packet (Word u) K H) (q : Fin K × Fin B) :
    (d.layout.payload p q).natDegree ≤ 4 * K ^ 2 := by
  simp only [Buckets.payload,Matrix.of_apply]
  split
  · simpa using d.shift_bound p q
  · simp

theorem root_bound (v : T → T) (i j : T) :
    (d.root v i j).natDegree ≤ 9 * K ^ 2 := by
  rw [root]
  split
  · rename_i h
    simp only [Buckets.matrix, Matrix.of_apply, Buckets.entry]
    split
    · apply (natDegree_monomial_le _).trans
      rw [show 9 * K ^ 2 = 5 * K ^ 2 + 4 * K ^ 2 by ring]
      exact Nat.add_le_add (d.row_bound _) (d.shift_bound _ _)
    · simp
  · simp

variable [Fintype T] [DecidableEq T]

theorem det_bound (v : T → T) :
    (d.root v).det.natDegree ≤ Fintype.card T * (9 * K ^ 2) := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i : T, 9 * K ^ 2 := sum_le_sum fun i _ => d.root_bound _ _ _
    _ = _ := by simp

omit [DecidableEq T] in
theorem mass_bound (v : T → T) : mass d.primary v ≤ Fintype.card T * u := by
  calc
    _ ≤ ∑ _i : T, u := sum_le_sum fun i _ => d.primary_bound (v i)
    _ = _ := by simp

section Native

variable {b : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (d : Routing (Cell b ⊕ P) A u K B H)
    (board : Board b) (R U E M : Finset (Candidate b))

theorem primary_degree :
    (SimplexOffsetRecovery.total board R U E d.primary d.form M).natDegree ≤
      Fintype.card (Cell b ⊕ P) * u := by
  unfold SimplexOffsetRecovery.total SimplexOffsetRecovery.marked
  exact natDegree_sum_le_of_forall_le _ _ fun f _ =>
    (natDegree_monomial_le _).trans (d.mass_bound (padded P f))

theorem secondary_degree (n : ℕ) :
    ((SimplexOffsetRecovery.total board R U E d.primary d.form M).coeff n).natDegree ≤
      2 * (Fintype.card (Cell b ⊕ P) * (9 * K ^ 2)) := by
  rw [SimplexOffsetRecovery.total, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun f _ => ?_
  rw [SimplexOffsetRecovery.marked, coeff_monomial]
  split
  · exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (d.det_bound (padded P f)))
  · simp

end Native
end
end Sudoku.Frontier.SimplexOffset.Routing

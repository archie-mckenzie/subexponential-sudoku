import Sudoku.Offset.OffsetBorderMatchRank
import Sudoku.Offset.OffsetScalarOps

/-! Evaluate the auxiliary permutation sign. We scan each ordered pair
of positions and add one unary pulse for each inversion. No enumeration
of permutations is required. -/
namespace Sudoku.Frontier.Offset.Border
open SimplexBlockSplit SimplexColorPair Finset
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A : ι → Type} [∀ i, Fintype (A i)]
  (e : ∀ i, Fin (Fintype.card (A i)) ≃ A i)
  (p : ∀ i, Pair (A i))
  (hr : Fast B x (fun i => List.ofFn ((p i).1.1 ∘ e i)))
  (hs : Fast B x (fun i => List.ofFn ((p i).1.2 ∘ e i)))

private theorem pulses {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).flatMap (fun j => unary (f j)) = unary (∑ j, f j) := by
  have list_eq (l : List (Fin n)) :
      l.flatMap (fun j => unary (f j)) = unary (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,ih,List.map_cons,List.sum_cons]
      simp [unary]
  rw [list_eq, ← List.sum_toFinset f (List.nodup_finRange _), List.toFinset_finRange]

include hr hs

private theorem inversion_count (j : ∀ i, Fin (Fintype.card (A i)))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => unary ((univ.filter (fun t =>
      t < j i ∧ ¬perm (e i) (p i) t < perm (e i) (p i) (j i))).card)) := by
  let f := fun i (t : Fin (Fintype.card (A i))) =>
    decide (t < j i ∧ ¬perm (e i) (p i) t < perm (e i) (p i) (j i))
  have h := color_size e _ hr
  have arg := matchArg h
  have ht := perm_lookup (fun z : Σ i, Fin (Fintype.card (A i)) => e z.1)
    (fun z => p z.1) (arg.fst.trans (hr.reindex Sigma.fst))
    (arg.fst.trans (hs.reindex Sigma.fst)) (fun z => z.2) arg.snd
  have hi := arg.snd.lt (arg.fst.trans (hj.reindex Sigma.fst))
  have hk := ht.lt (arg.fst.trans ((perm_lookup e p hr hs j hj).reindex Sigma.fst))
  apply (Fast.countFin f h ((hi.and hk.not).congr ?_)).congr
  · intro i
    simp only [f,decide_eq_true_eq]
  · intro z
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [f]

theorem inversions_fast :
    Fast B x (fun i => unary (inversions (perm (e i) (p i)))) := by
  let f := fun i (j : Fin (Fintype.card (A i))) =>
    (univ.filter (fun t => t < j ∧ ¬perm (e i) (p i) t < perm (e i) (p i) j)).card
  have h := color_size e _ hr
  have arg := matchArg h
  have step := inversion_count (fun z : Σ i, Fin (Fintype.card (A i)) => e z.1)
    (fun z => p z.1) (arg.fst.trans (hr.reindex Sigma.fst))
    (arg.fst.trans (hs.reindex Sigma.fst)) (fun z => z.2) arg.snd
  exact (Fast.tabFin (fun i j => unary (f i j)) h step).congr fun i => pulses (f i)

variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (A i)]

theorem sign_scalar {K : ι → Type} [∀ i, CommRing (K i)] (r : Scalar B x K)
    (c : ∀ i, I i → Bool) :
    r.Has (fun i => sign (K i) (c i) (p i).1.1 (p i).1.2 (matching (e i) (p i))) := by
  apply (r.pow (r.sub r.zero r.one) (inversions_fast e p hr hs)).congr
  intro i
  simp only [sign_perm,sign_inv,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    Int.cast_pow,Int.cast_neg,Int.cast_one,zero_sub]

theorem sign_bit (c : ∀ i, I i → Bool) :
    Fast B x (fun i =>
      [decide (sign ℤ (c i) (p i).1.1 (p i).1.2 (matching (e i) (p i)) = 1)]) := by
  have t := inversions_fast e p hr hs
  apply ((t.mod (Fast.const hr.1 (unary 2))).natEq (Fast.const hr.1 (unary 0))).congr
  intro i
  let n := inversions (perm (e i) (p i))
  have eq : ((-1:ℤ)^n = 1) ↔ n%2 = 0 := by
    rw [neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]
  unfold n at eq
  simp only [sign_perm,sign_inv,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    Int.cast_id,eq]

end
end Sudoku.Frontier.Offset.Border

import Sudoku.Offset.OffsetIter

/-! Arithmetic for the large-size schedule. Powers are formed by iteration
only when their unary result fits the budget. The logarithm scan stops
increasing its guess at the first infeasible power of two. -/
namespace Sudoku.Frontier.Offset.Fast
open DigitWireLang

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {a n : ι → ℕ}

theorem sqrt (ha : Fast B x (fun i => unary (a i))) :
    Fast B x (fun i => unary (a i).sqrt) := by
  refine (ha.nthRoot 2 (by decide)).congr fun i => congrArg unary ?_
  apply Nat.le_antisymm
  · exact Nat.le_sqrt'.mpr (Nat.pow_nthRoot_le (.inl (by decide)))
  · exact (Nat.le_nthRoot_iff (by decide)).mpr (Nat.sqrt_le' _)

private theorem stepInput (s : ι → ℕ → ℕ) (hn : Fast B x (fun i => unary (n i)))
    {M : ι → ℕ} (m : Small B M) (h : ∀ i j, j < n i → s i j ≤ M i) :
    let w := fun j : Σ i, Fin (n i) =>
      Offset.pair (x j.1) (Offset.pair (unary j.2.val) (unary (s j.1 j.2.val)))
    Fast (fun j => B j.1) w w := by
  intro w
  have h₀ := hn.1
  have h₁ := hn.small
  have u := Small.const B 1
  have q := (((h₀.add u).add h₀).add (((h₁.add u).add h₁).add m)).reindex
    (fun j : Σ i, Fin (n i) => j.1)
  refine Fast.refl (q.mono fun j => ?_)
  simp only [w, pair_length, unary_length, Function.comp_apply]
  have := j.2.isLt
  have := h _ _ this
  omega

private theorem powInput (ha : Fast B x (fun i => unary (a i)))
    (hn : Fast B x (fun i => unary (n i))) (s : Small B (fun i => a i ^ n i)) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (Offset.pair (unary j.2.val) (unary (a j.1 ^ j.2.val))))
      (fun j => unary (a j.1 ^ (j.2.val + 1))) := by
  have h := stepInput (fun i k => a i ^ k) hn (s.add (.const B 1)) (by
    intro i k hk
    by_cases hi : a i = 0
    · exact (Nat.pow_le_pow_left (show a i ≤ 1 by omega) k).trans (by simp)
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hi) hk.le).trans (Nat.le_succ _))
  have b := h.fst.trans (ha.reindex fun j : Σ i, Fin (n i) => j.1)
  exact (h.snd.snd.mul b).congr fun j => congrArg unary (pow_succ _ _).symm

theorem powVar (ha : Fast B x (fun i => unary (a i)))
    (hn : Fast B x (fun i => unary (n i))) (s : Small B (fun i => a i ^ n i)) :
    Fast B x (fun i => unary (a i ^ n i)) :=
  Fast.iter (fun i k => unary (a i ^ k)) hn (by simp; exact Fast.const hn.1 (unary 1))
    (powInput ha hn s)

private theorem logStep (n j : ℕ) :
    min j n.log2 + (if 2^(min j n.log2 + 1) ≤ n then 1 else 0) = min (j+1) n.log2 := by
  by_cases h : n = 0
  · subst n; simp
  simp only [← Nat.le_log2 h]
  split <;> omega

private theorem logPow (n j : ℕ) : 2^(min j n.log2+1) ≤ 2*(n+1) := by
  rw [pow_succ', Nat.mul_comm 2 (n+1), Nat.mul_comm 2]
  apply Nat.mul_le_mul_right 2
  by_cases h : n = 0
  · subst n; simp
  exact ((Nat.le_log2 h).mp (min_le_right _ _)).trans (Nat.le_succ n)

theorem log2 (hn : Fast B x (fun i => unary (n i))) :
    Fast B x (fun i => unary (n i).log2) := by
  let s := fun i j => min j (n i).log2
  have h := stepInput s hn hn.small (fun i _ _ => (min_le_right ..).trans (Nat.log2_le_self _))
  have u := h.fst.trans (hn.reindex fun j : Σ i, Fin (n i) => j.1)
  have q := h.snd.snd
  let D := fun j : Σ i, Fin (n i) => B j.1
  have l := Fast.const h.1 (unary 1)
  have t := Fast.const h.1 (unary 2)
  have pow := t.powVar (q.add l)
    (((Small.const D 2).mul (u.small.add (.const D 1))).mono (fun j => logPow _ _))
  have inc := (pow.le u).expr (.ifHead (.arg 0) (.lit (unary 1)) (.lit (unary 0)))
  have step := q.cat inc
  have run : Fast B x (fun i => unary (s i (n i))) := by
    apply Fast.iter (fun i j => unary (s i j)) hn
    · simp [s]; exact Fast.const hn.1 (unary 0)
    apply step.congr
    intro j
    change unary (s j.1 j.2.val) ++
      (if decide (2^(s j.1 j.2.val + 1) ≤ n j.1) then unary 1 else unary 0) =
      unary (s j.1 (j.2.val + 1))
    simp only [s, decide_eq_true_eq, ← logStep]
    split <;> simp only [unary, List.replicate_add]
  exact run.congr fun i => by simp [s, Nat.log2_le_self]
end Sudoku.Frontier.Offset.Fast

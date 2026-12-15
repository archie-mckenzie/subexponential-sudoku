import Sudoku.Offset.OffsetPow
import Sudoku.Offset.OffsetTest
import Sudoku.Offset.SimplexTaperShell

/-! Exact shell size from two binomial coefficients. The scanner computes
each new binomial by a single multiplication and exact division. Even the
omitted layers are counted without constructing the full simplex. -/
namespace Sudoku.Frontier.Offset.Fast
open Finset SimplexTaperShell SimplexTaperSize

variable {ι : Type} {T n k : ι → ℕ} {x : ι → Bits}

private theorem input (s : ι → ℕ → ℕ) (hn : Fast T x (fun i => unary (n i)))
    {M : ι → ℕ} (m : Small T M) (h : ∀ i j, j < n i → s i j ≤ M i) :
    let w := fun j : Σ i, Fin (n i) =>
      Offset.pair (x j.1) (Offset.pair (unary j.2.val) (unary (s j.1 j.2.val)))
    Fast (fun j => T j.1) w w := by
  intro w
  have h₀ := hn.1
  have h₁ := hn.small
  have u := Small.const T 1
  have q := (((h₀.add u).add h₀).add (((h₁.add u).add h₁).add m)).reindex
    (fun j : Σ i, Fin (n i) => j.1)
  refine Fast.refl (q.mono fun j => ?_)
  simp only [w, pair_length, unary_length, Function.comp_apply]
  have := j.2.isLt
  have := h _ _ this
  omega

theorem choose (hn : Fast T x (fun i => unary (n i))) (hk : Fast T x (fun i => unary (k i)))
    (s : Small T (fun i => 2^(n i))) : Fast T x (fun i => unary ((n i).choose (k i))) := by
  have h := input (fun i j => (n i).choose j) hk s
    (fun _ _ _ => Nat.choose_le_two_pow _ _)
  have a := h.fst.trans (hn.reindex fun j : Σ i, Fin (k i) => j.1)
  have j := h.snd.fst
  have top := h.snd.snd.mul (a.sub j)
  apply Fast.iter (fun i j => unary ((n i).choose j)) hk
  · simpa only [Nat.choose_zero_right] using Fast.const hk.1 (unary 1)
  apply (top.div (j.add (Fast.const h.1 (unary 1)))).congr
  intro r
  simp only [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem factorial (hn : Fast T x (fun i => unary (n i)))
    (s : Small T (fun i => (n i).factorial)) :
    Fast T x (fun i => unary ((n i).factorial)) := by
  have h := input (fun _ j => j.factorial) hn s (fun _ _ hj => Nat.factorial_le hj.le)
  apply Fast.iter (fun _ j => unary j.factorial) hn
  · exact Fast.const hn.1 (unary 1)
  exact ((h.snd.fst.add (Fast.const h.1 (unary 1))).mul h.snd.snd).congr
    fun _ => congrArg unary (Nat.factorial_succ _).symm

theorem shell_count (h S J : ℕ) :
    (shell h S J).card =
      (S+h).choose h - (if J+1 ≤ S then (S-(J+1)+h).choose h else 0) := by
  have split : shell h S J = univ \ layer h S (J+1) none := by
    ext a
    simp [shell,layer]
  rw [split,card_sdiff_of_subset (subset_univ _),card_univ,all_count]
  split
  · rw [layer_count _ _ (by assumption)]
  · have empty : layer h S (J+1) none = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have low := (mem_filter.mp ha).2
      rw [slack] at low
      omega
    simp [empty]

variable {h S J : ι → ℕ}
theorem shellCard (hh : Fast T x (fun i => unary (h i)))
    (hS : Fast T x (fun i => unary (S i))) (hJ : Fast T x (fun i => unary (J i)))
    (s : Small T (fun i => 2^(S i + h i))) :
    Fast T x (fun i => unary (shell (h i) (S i) (J i)).card) := by
  have e := hJ.add (Fast.const hh.1 (unary 1))
  have t := ((hS.sub e).add hh).choose hh
    (s.mono fun i => Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.sub_le ..) _))
  have l := (hS.add hh).choose hh s
  have rem := (e.le hS).cond t (Fast.const hh.1 (unary 0))
  have low : Fast T x (fun i => unary
      (if J i + 1 ≤ S i then (S i - (J i+1) + h i).choose (h i) else 0)) := by
    apply rem.congr
    intro i
    simp only [decide_eq_true_eq]
    split <;> rfl
  exact (l.sub low).congr fun i => congrArg unary (shell_count ..).symm

end Sudoku.Frontier.Offset.Fast

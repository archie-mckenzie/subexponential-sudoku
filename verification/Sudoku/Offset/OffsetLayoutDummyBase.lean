import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTest

/-! The compacted vector of selected entries can be emitted by a bounded scan.
Increasing ordinals lose at most the number of discarded positions. -/
namespace Sudoku.Frontier.Offset.Layout.Dummy
open Finset

theorem spread {p n : ℕ} (f : Fin p ↪o Fin n) (a b : Fin p) (hab : a ≤ b) :
    a.val + (f b).val ≥ b.val + (f a).val := by
  suffices h : ∀ k, ∀ hk : a.val + k < p,
      (f a).val + k ≤ (f ⟨a.val+k,hk⟩).val by
    have le := h (b.val - a.val) (by omega)
    have he : a.val + (b.val-a.val) = b.val := by omega
    simp only [he, Fin.eta] at le
    omega
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hl : a.val + k < p := by omega
    have hh : (f ⟨a.val+k,hl⟩).val < (f ⟨a.val+(k+1),hk⟩).val :=
      f.strictMono (Fin.mk_lt_mk.mpr (by omega))
    exact (Nat.succ_le_succ (ih hl)).trans hh

theorem value_bounds {p n : ℕ} (f : Fin p ↪o Fin n) (a : Fin p) :
    a.val ≤ (f a).val ∧ (f a).val + p ≤ a.val + n := by
  have hp : 0 < p := Nat.zero_lt_of_lt a.isLt
  have low := spread f ⟨0, by omega⟩ a (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have high := spread f a ⟨p-1,by omega⟩ (show a.val ≤ p-1 by omega)
  simp only at low high
  omega

private theorem flat_filter {α : Type} (l : List α) (g : α → Bool) (a : α → Bits) :
    l.flatMap (fun j => if g j then pair (a j) [] else []) =
      (l.filter g).flatMap (fun j => pair (a j) []) := by
  induction l with
  | nil => rfl
  | cons j l ih => cases h : g j <;> simp [h, ih]

private theorem filter_sorted {n : ℕ} (g : Fin n → Bool) :
    (List.finRange n).filter g = (univ.filter fun j => g j = true).sort := by
  symm
  apply (Finset.sortedLT_sort _).eq_of_mem_iff
  · exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  · simp

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n p : ι → ℕ}

theorem compact (s : ∀ i, Finset (Fin (n i))) (size : ∀ i, (s i).card = p i)
    (a : ∀ i, Fin (n i) → Bits) (hn : Fast B x (fun i => unary (n i)))
    (hg : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => [decide (j.2 ∈ s j.1)]))
    (ha : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => a j.1 j.2)) :
    Fast B x (fun i => vec (p i) fun j => a i ((s i).orderEmbOfFin (size i) j)) := by
  let g i j := decide (j ∈ s i)
  apply (Fast.tabFin (fun i j => if g i j then pair (a i j) [] else []) hn
    (hg.cond (ha.pair (Fast.const ha.1 [])) (Fast.const ha.1 []))).congr
  intro i
  have hs : (univ.filter fun j => g i j = true) = s i := by ext; simp [g]
  rw [flat_filter, filter_sorted, hs, ← listMap_orderEmbOfFin_finRange _ (size i),
    List.flatMap_map]
  rfl

theorem context (hn : Fast B x (fun i => unary (n i))) :
    let v := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) v v := by
  intro v
  let π := fun j : Σ i, Fin (n i) => j.1
  apply Fast.refl
  exact (hn.1.reindex π).pair ((hn.small.reindex π).mono (fun j => by
    simp only [Function.comp_apply, π, unary_length]
    exact j.2.isLt.le))

end Sudoku.Frontier.Offset.Layout.Dummy

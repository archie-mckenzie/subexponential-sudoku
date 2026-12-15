import Sudoku.Offset.OffsetRankFast
import Sudoku.Offset.OffsetBorderMatchRank

/-! Uniform rank and inverse rank of a filtered set and a Boolean fibre.
The order agrees with the auxiliary matching in a determinant split.
Only the ambient membership bitmap is supplied. -/
namespace Sudoku.Frontier.Offset.Rank

open SimplexBlockSplit
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {A : ι → Type} [∀ i, Fintype (A i)]
  (e : ∀ i, Enum (A i)) (c : ∀ i, A i → Bool) {b : ι → Bool}

theorem bitmap
    (h : Fast B x (fun i => unary (Fintype.card (A i))))
    (hs : Fast (fun j : Σ i, Fin (Fintype.card (A i)) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val))
      (fun j => [c j.1 (e j.1 j.2)])) :
    Fast B x (fun i => List.ofFn (c i ∘ e i)) := by
  apply (Fast.tabFin (fun i j => [c i (e i j)]) h hs).congr
  intro i
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem (by simp)
  intro j hj hk
  simp

theorem fiber_encode
    (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (hb : Fast B x (fun i => [b i]))
    (u : ∀ i, Fiber (c i) (b i))
    (hu : Fast B x (fun i => unary ((e i).symm (u i).val).val)) :
    Fast B x (fun i => unary ((Border.fiber (e i) (c i) (b i)).symm (u i)).val) :=
  Border.prior_fast e c hc hb hu

theorem fiber_decode
    (hc : Fast B x (fun i => List.ofFn (c i ∘ e i)))
    (hb : Fast B x (fun i => [b i]))
    (u : ∀ i, Fiber (c i) (b i))
    (hu : Fast B x (fun i => unary ((Border.fiber (e i) (c i) (b i)).symm (u i)).val)) :
    Fast B x (fun i => unary ((e i).symm (u i).val).val) :=
  (Border.fiber_lookup e c hc hb (fun i => (Border.fiber (e i) (c i) (b i)).symm (u i)) hu).congr
    (fun i => by rw [Equiv.apply_symm_apply])

variable [∀ i, DecidableEq (A i)] (s : ∀ i, Finset (A i))

theorem member (hs : Fast B x (fun i => List.ofFn (selected (s i) ∘ e i)))
    (v : ∀ i, A i)
    (hv : Fast B x (fun i => unary ((e i).symm (v i)).val)) :
    Fast B x (fun i => [decide (v i ∈ s i)]) :=
  (Border.color_get e (fun i => selected (s i)) hs (fun i => (e i).symm (v i)) hv).congr
    fun i => by rw [Equiv.apply_symm_apply]; rfl

theorem sub_card (hs : Fast B x (fun i => List.ofFn (selected (s i) ∘ e i))) :
    Fast B x (fun i => unary (Fintype.card ↥(s i))) :=
  (Border.fiber_size e (fun i => selected (s i)) hs (Fast.const hs.1 [true])).congr
    fun i => congrArg unary (Fintype.card_congr (subEquiv (s i)))

theorem sub_encode (hs : Fast B x (fun i => List.ofFn (selected (s i) ∘ e i)))
    (u : ∀ i, ↥(s i))
    (hu : Fast B x (fun i => unary ((e i).symm (u i).val).val)) :
    Fast B x (fun i => unary ((sub (e i) (s i)).symm (u i)).val) :=
  Border.prior_fast e (fun i => selected (s i)) hs (Fast.const hs.1 [true]) hu

theorem sub_decode (hs : Fast B x (fun i => List.ofFn (selected (s i) ∘ e i)))
    (u : ∀ i, ↥(s i))
    (hu : Fast B x (fun i => unary ((sub (e i) (s i)).symm (u i)).val)) :
    Fast B x (fun i => unary ((e i).symm (u i).val).val) :=
  fiber_decode e (fun i => selected (s i)) hs (Fast.const hs.1 [true])
    (fun i => (subEquiv (s i)).symm (u i)) hu

theorem sub_lookup (hs : Fast B x (fun i => List.ofFn (selected (s i) ∘ e i)))
    (j : ∀ i, Fin (Fintype.card ↥(s i)))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => unary ((e i).symm (sub (e i) (s i) (j i)).val).val) :=
  sub_decode e s hs (fun i => sub (e i) (s i) (j i))
    (hj.congr fun i => by rw [Equiv.symm_apply_apply])

end
end Sudoku.Frontier.Offset.Rank

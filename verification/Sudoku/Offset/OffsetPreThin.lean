import Sudoku.Offset.OffsetPreLoad

/-! Direct bitmap thinning by the two fixed passes and arithmetic digits.
The loop bounds depend only on the side and the common allowance. -/
namespace Sudoku.Frontier.OffsetPre
set_option maxHeartbeats 650000

open Finset InputIndices SimplexSweepBranch Offset
variable {ι : Type} {B b k n t : ι → ℕ} {x : ι → Bits}
  {A W : ∀ i, Mask (b i)} {p : ∀ i, Candidate (b i)}

theorem fast_emit (hb : Fast B x (fun i => unary (b i)))
    (ha : Fast (fun j : Σ i, Fin (b i ^ 6) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => [decide ((candidateEquiv (b j.1)).symm j.2 ∈ A j.1)])) :
    Fast B x (fun i => emit (A i)) := by
  let f i (v : Fin (b i ^ 6)) := [decide ((candidateEquiv (b i)).symm v ∈ A i)]
  exact (Fast.tabFin f (hb.pow 6) ha).congr fun i => by
    simp only [f,emit,← List.map_eq_flatMap]

theorem fast_pick (hb : Fast B x (fun i => unary (b i)))
    (hn : Fast B x (fun i => unary (n i)))
    (ht : Fast B x (fun i => unary (t i)))
    (hp : Fast B x (fun i => unary (candidateEquiv (b i) (p i)).val))
    (hs : Small B (fun i => (b i^6+1) ^ n i)) :
    Fast B x (fun i => [decide (p i ∈ picks (b i) (n i) (t i))]) := by
  let π := fun j : Σ i, Fin (n i) => j.1
  let f i (j : Fin (n i)) := decide
    (t i / (b i ^ 6 + 1)^j.val % (b i ^ 6 + 1) = (candidateEquiv (b i) (p i)).val)
  have env := indexed_input hn
  have D := env.fst.trans (((hb.pow 6).add (.const hb.1 (unary 1))).reindex π)
  have T := env.fst.trans (ht.reindex π)
  have P := env.fst.trans (hp.reindex π)
  have exp := D.powVar env.snd ((hs.reindex π).mono fun j =>
    Nat.pow_le_pow_right (Nat.succ_pos _) j.2.isLt.le)
  apply (Fast.anyFin f hn (((T.div exp).mod D).natEq P)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [f, decide_eq_true_eq, picks_iff]

theorem fast_picks (hb : Fast B x (fun i => unary (b i)))
    (hn : Fast B x (fun i => unary (n i)))
    (ht : Fast B x (fun i => unary (t i)))
    (hs : Small B (fun i => (b i^6+1) ^ n i)) :
    Fast B x (fun i => emit (picks (b i) (n i) (t i))) := by
  apply fast_emit (b := b) hb
  let π := fun j : Σ i, Fin (b i ^ 6) => j.1
  have env := indexed_input (hb.pow 6)
  apply fast_pick (b := b ∘ π) (p := fun j => (candidateEquiv (b j.1)).symm j.2)
    (env.fst.trans (hb.reindex π)) (env.fst.trans (hn.reindex π))
    (env.fst.trans (ht.reindex π)) _ (hs.reindex π)
  exact env.snd.congr fun j => by simp only [Function.comp_apply, π, Equiv.apply_symm_apply]

theorem fast_first (hb : Fast B x (fun i => unary (b i)))
    (hk : Fast B x (fun i => unary (k i)))
    (ha : Fast B x (fun i => emit (A i))) (hw : Fast B x (fun i => emit (W i))) :
    Fast B x (fun i => emit (firstPass (k i) (A i) (W i))) := by
  apply fast_emit (b := b) hb
  let π := fun j : Σ i, Fin (b i ^ 6) => j.1
  let q := fun j : Σ i, Fin (b i ^ 6) => (candidateEquiv (b j.1)).symm j.2
  have env := indexed_input (hb.pow 6)
  have H := env.fst.trans (hb.reindex π)
  have E := env.fst.trans (ha.reindex π)
  have V := env.fst.trans (hw.reindex π)
  have K := env.fst.trans (hk.reindex π)
  have P : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (candidateEquiv (b (π j)) (q j)).val) :=
    env.snd.congr fun j => by simp only [q,π,Equiv.apply_symm_apply]
  have accepted := (fast_member (b := b ∘ π) (A := fun j => A j.1) (p := q) E P).boolAnd
    ((fast_light (b := b ∘ π) (A := fun j => A j.1) (p := q) H K E P).boolOr (fast_member (b := b ∘ π) (A := fun j => W j.1) (p := q) V P))
  apply accepted.congr
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [firstPass,mem_filter,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  rfl

theorem fast_second (hb : Fast B x (fun i => unary (b i)))
    (hk : Fast B x (fun i => unary (k i)))
    (ha : Fast B x (fun i => emit (A i))) :
    Fast B x (fun i => emit (secondPass (k i) (A i))) := by
  apply fast_emit (b := b) hb
  let π := fun j : Σ i, Fin (b i ^ 6) => j.1
  let q := fun j : Σ i, Fin (b i ^ 6) => (candidateEquiv (b j.1)).symm j.2
  have env := indexed_input (hb.pow 6)
  have H := env.fst.trans (hb.reindex π)
  have E := env.fst.trans (ha.reindex π)
  have K := env.fst.trans (hk.reindex π)
  have P : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (candidateEquiv (b (π j)) (q j)).val) :=
    env.snd.congr fun j => by simp only [q,π,Equiv.apply_symm_apply]
  have accepted := (fast_member (b := b ∘ π) (A := fun j => A j.1) (p := q) E P).boolAnd (fast_light (b := b ∘ π) (A := fun j => A j.1) (p := q) H K E P)
  apply accepted.congr
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [secondPass,mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  rfl

end Sudoku.Frontier.OffsetPre

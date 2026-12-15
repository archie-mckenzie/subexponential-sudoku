import Sudoku.Offset.OffsetPrePick
import Sudoku.Offset.OffsetTab
import Sudoku.Offset.OffsetNatIncident
import Sudoku.Offset.OffsetPow

/-! Uniform word computations used to thin a mask. Every requirement
degree is counted directly by a loop over the original candidate ranks. -/
namespace Sudoku.Frontier.OffsetPre

open Finset InputIndices SimplexSweepBranch Offset
variable {ι : Type} {B b k n : ι → ℕ} {x : ι → Bits}
  {A : ∀ i, Mask (b i)} {p : ∀ i, Candidate (b i)} {r : ∀ i, Requirement (b i)}

theorem indexed_input (hn : Fast B x (fun i => unary (n i))) :
    let env := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) env env := by
  intro env
  let π := fun j : Σ i, Fin (n i) => j.1
  have hx := hn.1.reindex π
  have hj : Small (B ∘ π) (fun j => j.2.val) :=
    (hn.small.reindex π).mono fun j => j.2.isLt.le
  apply Fast.refl
  simp only [env,pair_length,unary_length]
  exact ((hx.add (.const _ 1)).add hx).add hj

theorem fast_member (ha : Fast B x (fun i => emit (A i)))
    (hp : Fast B x (fun i => unary (candidateEquiv (b i) (p i)).val)) :
    Fast B x (fun i => [decide (p i ∈ A i)]) := by
  apply (ha.bit hp).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← mem_start (emit_length _),start_emit]

private theorem indexed_count {s : ℕ} (M : Mask s) (u : Requirement s) :
    (univ.filter fun i : Fin (s^6) =>
      (candidateEquiv s).symm i ∈ M ∧ u ∈ candidateEdge ((candidateEquiv s).symm i)).card =
      load M u := by
  rw [← card_image_of_injective _ (candidateEquiv s).symm.injective]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  · intro h
    exact ⟨candidateEquiv s q, by simpa only [Equiv.symm_apply_apply] using h,
      Equiv.symm_apply_apply ..⟩

set_option maxHeartbeats 750000 in
theorem fast_load (hb : Fast B x (fun i => unary (b i)))
    (ha : Fast B x (fun i => emit (A i)))
    (hr : Fast B x (fun i => unary (requirementEquiv (b i) (r i)).val)) :
    Fast B x (fun i => unary (load (A i) (r i))) := by
  let π := fun j : Σ i, Fin (b i ^ 6) => j.1
  let q i (j : Fin (b i ^ 6)) := (candidateEquiv (b i)).symm j
  let f i j := decide (q i j ∈ A i) && decide (r i ∈ candidateEdge (q i j))
  have env := indexed_input (hb.pow 6)
  have H := env.fst.trans (hb.reindex π)
  have E := env.fst.trans (ha.reindex π)
  have R := env.fst.trans (hr.reindex π)
  have P : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (candidateEquiv (b (π j)) (q j.1 j.2)).val) :=
    env.snd.congr fun j => by simp only [q,π,Equiv.apply_symm_apply]
  have both := (fast_member (b := b ∘ π) (A := fun j => A j.1) (p := fun j => q j.1 j.2) E P).boolAnd
    (Fast.incident (b := b ∘ π) (p := fun j => q j.1 j.2) (r := fun j => r j.1) H P R)
  apply (Fast.countFin f (hb.pow 6) both).congr
  intro i
  simp only [f,q,Bool.and_eq_true,decide_eq_true_eq,indexed_count]

set_option maxHeartbeats 750000 in
theorem fast_light (hb : Fast B x (fun i => unary (b i)))
    (hk : Fast B x (fun i => unary (k i)))
    (ha : Fast B x (fun i => emit (A i)))
    (hp : Fast B x (fun i => unary (candidateEquiv (b i) (p i)).val)) :
    Fast B x (fun i => [decide (light (k i) (A i) (p i))]) := by
  let π := fun j : Σ i, Fin (4 * b i ^ 4) => j.1
  let u i (j : Fin (4 * b i ^ 4)) := (requirementEquiv (b i)).symm j
  let f i j := !(decide (u i j ∈ candidateEdge (p i))) || decide (load (A i) (u i j) ≤ k i)
  have cnt := (Fast.const hb.1 (unary 4)).mul (hb.pow 4)
  have env := indexed_input cnt
  have H := env.fst.trans (hb.reindex π)
  have E := env.fst.trans (ha.reindex π)
  have P := env.fst.trans (hp.reindex π)
  have K := env.fst.trans (hk.reindex π)
  have R : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (requirementEquiv (b (π j)) (u j.1 j.2)).val) :=
    env.snd.congr fun j => by simp only [u,π,Equiv.apply_symm_apply]
  have inc := Fast.incident (b := b ∘ π) (p := fun j => p j.1) (r := fun j => u j.1 j.2) H P R
  have size := fast_load (b := b ∘ π) (A := fun j => A j.1) (r := fun j => u j.1 j.2) H E R
  apply (Fast.allFin f cnt (inc.boolNot.boolOr (size.le K))).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [decide_eq_true_eq,f,u,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not, ← imp_iff_not_or, light]
  constructor
  · intro h r
    obtain ⟨j,rfl⟩ := (requirementEquiv (b i)).symm.surjective r
    exact h j
  · exact fun h _ => h _

end Sudoku.Frontier.OffsetPre

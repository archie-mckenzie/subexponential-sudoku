import Sudoku.Offset.OffsetPreLoad

/-! Check a candidate set by counting all four families of requirements.
For an empty board the universal test has zero iterations. -/
namespace Sudoku.Frontier.Offset.Exhaust
open OffsetPre SimplexSweepBranch InputIndices

def covered {b : ℕ} (A : Mask b) : Prop :=
  ∀ r : Requirement b, load A r = 1

instance {b : ℕ} (A : Mask b) : Decidable (covered A) := by
  unfold covered
  infer_instance

theorem fast_covered {ι : Type} {B b : ι → ℕ} {x : ι → Bits} {A : ∀ i, Mask (b i)}
    (hb : Fast B x (fun i => unary (b i))) (ha : Fast B x (fun i => emit (A i))) :
    Fast B x (fun i => [decide (covered (A i))]) := by
  let π := fun j : Σ i, Fin (4 * b i ^ 4) => j.1
  let u i (j : Fin (4 * b i ^ 4)) := (requirementEquiv (b i)).symm j
  let f i j := decide (load (A i) (u i j) = 1)
  have cnt := (Fast.const hb.1 (unary 4)).mul (hb.pow 4)
  have env := indexed_input cnt
  have H := env.fst.trans (hb.reindex π)
  have E := env.fst.trans (ha.reindex π)
  have R : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (requirementEquiv (b (π j)) (u j.1 j.2)).val) :=
    env.snd.congr fun j => by simp only [u,π,Equiv.apply_symm_apply]
  have size := fast_load (b := b ∘ π) (A := fun j => A j.1) (r := fun j => u j.1 j.2) H E R
  apply (Fast.allFin f cnt (size.natEq (.const size.1 (unary 1)))).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [decide_eq_true_eq, f, u, covered]
  constructor
  · intro h r
    obtain ⟨j,rfl⟩ := (requirementEquiv (b i)).symm.surjective r
    exact h j
  · exact fun h _ => h _

end Sudoku.Frontier.Offset.Exhaust

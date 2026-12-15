import Sudoku.Offset.OffsetPreLoad

/-! Check that every selected placement is permitted. Both masks use
the original arithmetic order, including the empty case. -/
namespace Sudoku.Frontier.Offset.Exhaust

open OffsetPre SimplexSweepBranch InputIndices

theorem fast_subset {ι : Type} {B b : ι → ℕ} {x : ι → Bits} {A W : ∀ i, Mask (b i)}
    (hb : Fast B x (fun i => unary (b i)))
    (ha : Fast B x (fun i => emit (A i))) (hw : Fast B x (fun i => emit (W i))) :
    Fast B x (fun i => [decide (A i ⊆ W i)]) := by
  let π := fun j : Σ i, Fin (b i ^ 6) => j.1
  let q i (j : Fin (b i ^ 6)) := (candidateEquiv (b i)).symm j
  let f i j := !(decide (q i j ∈ A i)) || decide (q i j ∈ W i)
  have env := indexed_input (hb.pow 6)
  have P : Fast (fun j => B (π j)) (fun j => pair (x (π j)) (unary j.2.val))
      (fun j => unary (candidateEquiv (b (π j)) (q j.1 j.2)).val) :=
    env.snd.congr fun j => by simp only [q,π,Equiv.apply_symm_apply]
  have a := fast_member (b := b ∘ π) (A := fun j => A j.1) (p := fun j => q j.1 j.2)
    (env.fst.trans (ha.reindex π)) P
  have w := fast_member (b := b ∘ π) (A := fun j => W j.1) (p := fun j => q j.1 j.2)
    (env.fst.trans (hw.reindex π)) P
  apply (Fast.allFin f (hb.pow 6) (a.boolNot.boolOr w)).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [f,q,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,← imp_iff_not_or]
  constructor
  · intro h p hp
    obtain ⟨j,rfl⟩ := (candidateEquiv (b i)).symm.surjective p
    exact h j hp
  · exact fun h _ => fun hp => h hp

end Sudoku.Frontier.Offset.Exhaust

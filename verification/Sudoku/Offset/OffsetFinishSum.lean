import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetJet
import Sudoku.Offset.OffsetScalarOps

/-! A sum over variable finite sets is executable when both indexing
bijections are fixed by the input format and their cardinalities are known.
The inner computation receives just two unary indices. -/
namespace Sudoku.Frontier.Offset.Runner
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K A D : ι → Type} [∀ i, CommRing (K i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (D i)]

abbrev Both (A D : ι → Type) := Σ i, A i × D i

theorem doubleSum (r : Scalar B x K) (ea : ∀ i, Enum (A i)) (ed : ∀ i, Enum (D i))
    (ha : Fast B x (fun i => unary (Fintype.card (A i))))
    (hd : Fast B x (fun i => unary (Fintype.card (D i))))
    (z : ∀ i, A i → D i → K i)
    (hz : Fast (fun j : Both A D => B j.1)
      (fun j => pair (pair (x j.1) (pos (ea j.1) j.2.1)) (pos (ed j.1) j.2.2))
      (fun j => r.rep j.1 (z j.1 j.2.1 j.2.2))) :
    r.Has (fun i => ∑ l, ∑ q, z i l q) := by
  let U := Σ i, Fin (Fintype.card (A i))
  let π : U → ι := Sigma.fst
  let V := Σ j : U, Fin (Fintype.card (D (π j)))
  let f : V → Both A D := fun j => ⟨j.1.1,ea j.1.1 j.1.2,ed j.1.1 j.2⟩
  have ctx := Scalar.extendFin ha
  let r' := r.pull π ctx.fst
  have he : Fast (fun j : V => B j.1.1)
      (fun j => pair (pair (x j.1.1) (unary j.1.2.val)) (unary j.2.val))
      (fun j => r.rep j.1.1 (z j.1.1 (ea j.1.1 j.1.2) (ed j.1.1 j.2))) := by
    simpa only [Function.comp_def,f,Leaf.rank,pos,Equiv.symm_apply_apply] using hz.reindex f
  have inner := r'.sum (n := fun j => Fintype.card (D (π j)))
    (fun j q => z j.1 (ea j.1 j.2) (ed j.1 q)) (ctx.fst.trans (hd.reindex π)) he
  have both := r.sum (fun i l => ∑ q, z i (ea i l) (ed i q)) ha inner
  apply both.congr
  intro i
  apply congrArg (r.rep i)
  simp_rw [Equiv.sum_comp (ed i) (z i _)]
  exact Equiv.sum_comp (ea i) (fun l => ∑ q, z i l q)

theorem doubleCtx (ea : ∀ i, Enum (A i)) (ed : ∀ i, Enum (D i))
    (ha : Fast B x (fun i => unary (Fintype.card (A i))))
    (hd : Fast B x (fun i => unary (Fintype.card (D i)))) :
    let y := fun j : Both A D => pair (pair (x j.1) (pos (ea j.1) j.2.1)) (pos (ed j.1) j.2.2)
    Fast (fun j => B j.1) y y := by
  let π : Both A D → ι := Sigma.fst
  apply Fast.refl
  apply Small.pair
  · apply Small.pair (ha.1.reindex π)
    simp only [pos,unary_length]
    exact (ha.small.reindex π).mono (fun j => ((ea j.1).symm j.2.1).isLt.le)
  · simp only [pos,unary_length]
    exact (hd.small.reindex π).mono (fun j => ((ed j.1).symm j.2.2).isLt.le)
end Sudoku.Frontier.Offset.Runner

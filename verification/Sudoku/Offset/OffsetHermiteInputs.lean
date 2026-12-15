import Sudoku.Offset.OffsetHermiteSpecialize
import Sudoku.Offset.OffsetHermiteDrop

/-! Executable transfer of each scalar table in the recursive call.
The group test and translation use an index into the existing table.
No inactive site is enumerated to compute a packet value. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexJets Hermite
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K P F : ι → Type} [∀ i, CommRing (K i)]
  {m R H v h : ι → ℕ}

private theorem lookup {w : ∀ i, Fin (v i) → Bits}
    (hv : Num B x v) (hw : Fast B x (fun i => vec (v i) (w i))) :
    At (B := B) (x := x) v w := by
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  exact Fast.get (n := v ∘ f) (f := fun j => w (f j)) (j := fun j => j.2)
    (u.fst.trans (hw.reindex f)) u.snd

variable {r : Scalar B x K} {p : Port P} {f : Port F}
  {d : Datum K P F v h} {k : ∀ i, Fin (v i)}

private theorem moveTable {g : ∀ i, Fin (v i) → Fin (h i)}
    {a : ∀ i, Fin (v i) → K i} {b : ∀ i, Fin (h i) → K i}
    (hm : Num B x m) (hH : Num B x H) (hR : Num B x R)
    (hv : Num B x v) (hh : Num B x h) (hk : Idx B x k)
    (hg : Groups B x g) (ha : Values r a) (hb : Values r b) :
    Values (r.jet hH) (fun i (j : Fin (h i)) => jet (H i) (point (K i) (k i))
      (slide (m i) (R i) (fun l => decide (g i l = j)) (a i) (b i j))) := by
  apply Fast.vec _ hh
  let I := Σ i, Fin (h i)
  let π : I → ι := Sigma.fst
  have u := Scalar.extendFin hh
  let q := r.pull π u.fst
  have hv' := u.fst.trans (hv.reindex π)
  have hg' := lookup (v := v ∘ π) (w := fun j l => unary (g j.1 l).val)
    hv' (u.fst.trans (hg.reindex π))
  have ha' := lookup (v := v ∘ π) (w := fun j l => q.rep j (a j.1 l))
    hv' (u.fst.trans (ha.reindex π))
  have hb' := lookup (w := fun i j => r.rep i (b i j)) hh hb
  have z := Scalar.extendFin (n := v ∘ π) hv'
  have mask := hg'.natEq z.fst.snd
  refine slide_fast q (m := m ∘ π) (H := H ∘ π) (R := R ∘ π) (v := v ∘ π)
    (u.fst.trans (hm.reindex π)) (u.fst.trans (hH.reindex π)) (u.fst.trans (hR.reindex π))
    hv' (k := fun j => k j.1) (u.fst.trans (hk.reindex π))
    (fun j l => decide (g j.1 l = j.2)) (fun j => a j.1)
    (old := fun j => b j.1 j.2) ?_ ha' hb'
  exact mask.congr fun j => by simp only [Fin.val_inj]

theorem Inputs.dataAt (a : Inputs r p f d) (hm : Num B x m) (hH : Num B x H)
    (hR : Num B x R) (hv : Num B x v) (hh : Num B x h) (hk : Idx B x k) :
    Inputs (r.jet hH) p f (fun i => Hermite.dataAt (m i) (d i) (R i) (H i) (k i)) where
  pinj := a.pinj
  finj := a.finj
  g := a.g
  a := by
    apply Fast.vec _ hv
    let I := Σ i, Fin (v i)
    let π : I → ι := Sigma.fst
    have u := Scalar.extendFin hv
    let q := r.pull π u.fst
    exact motion_fast q (m := m ∘ π) (H := H ∘ π) (v := v ∘ π)
      (j := fun j => j.2) (k := fun j => k j.1) (a := fun j => (d j.1).a j.2)
      (u.fst.trans (hm.reindex π)) (u.fst.trans (hH.reindex π))
      u.snd (u.fst.trans (hk.reindex π))
      (lookup (w := fun i j => r.rep i ((d i).a j)) hv a.a)
  U := by
    let I := Σ i, P i × F i
    let π : I → ι := Sigma.fst
    have u := Fast.refl a.U.1
    exact (r.pull π u.fst).jetLift (n := H ∘ π)
      (a := fun j => (d j.1).U j.2.1 j.2.2) (u.fst.trans (hH.reindex π)) a.U
  v := by
    let I := Σ i, P i
    let π : I → ι := Sigma.fst
    have u := Fast.refl a.v.1
    have hv' := u.fst.trans (hv.reindex π)
    apply Fast.vec _ hv'
    let J := Σ i : I, Fin (v i.1)
    let t : J → ι := fun j => j.1.1
    have w := Scalar.extendFin (n := v ∘ π) hv'
    exact (r.pull t w.fst.fst).jetLift (n := H ∘ t)
      (a := fun j => (d j.1.1).v j.1.2 j.2) (w.fst.fst.trans (hH.reindex t))
      (lookup (v := v ∘ π) (w := fun j l => r.rep j.1 ((d j.1).v j.2 l)) hv' a.v)
  w := by
    let I := Σ i, P i
    let π : I → ι := Sigma.fst
    have u := Fast.refl a.v.1
    exact moveTable (r := r.pull π u.fst) (v := v ∘ π) (h := h ∘ π)
      (k := fun j => k j.1) (g := fun j => (d j.1).g)
      (a := fun j => (d j.1).v j.2) (b := fun j => (d j.1).w j.2)
      (m := m ∘ π) (H := H ∘ π) (R := R ∘ π)
      (u.fst.trans (hm.reindex π)) (u.fst.trans (hH.reindex π))
      (u.fst.trans (hR.reindex π)) (u.fst.trans (hv.reindex π))
      (u.fst.trans (hh.reindex π)) (u.fst.trans (hk.reindex π))
      (u.fst.trans (a.g.reindex π)) a.v a.w

end
end Sudoku.Frontier.Offset.Kernel

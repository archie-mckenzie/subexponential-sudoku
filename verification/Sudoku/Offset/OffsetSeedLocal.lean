import Sudoku.Offset.OffsetSeedLocalWeight

open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 65000
set_option maxRecDepth 290

/-! Evaluate each option weight as an indexed loop. The local rank is
used only when the current row belongs to the queried site. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexCallRoot SimplexResidueRoot
open OffsetCatalog (SiteAt Options)
open Finset
open Leaf (rank)
noncomputable section
namespace Local

variable (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : access d) (gate : G)

variable {ι : Type} {x : ι → Bits} {q : ι → Test}

include tables gate in
private theorem fastFactor (s : ∀ i, SiteAt (q i).1)
    (v : ∀ i, Options (q i).1 (s i)) (r : ∀ i, rows (q i).1)
    (hx : Fast (fun i => T (q i)) x (fun i => input (q i)))
    (hs : Fast (fun i => T (q i)) x (fun i => unary (rank (ex (q i).1) (s i))))
    (hv : Fast (fun i => T (q i)) x (fun i => unary (rank (g.e (q i).1 (s i)) (v i))))
    (hr : Fast (fun i => T (q i)) x (fun i => unary (enum (q i).1 (r i)).val)) :
    Fast (fun i => T (q i)) x (fun i =>
      (ring gate).rep (q i) (factor g d prep (q i) (s i) (v i) (r i))) := by
  let y := fun i => (q i).1
  let t := fun i => (d (y i)).owner (r i)
  let test := fun i => decide (rank (ex (y i)) (t i) = rank (ex (y i)) (s i))
  have hit : Fast (fun i => T (q i)) x (fun i => [test i]) :=
    (readOwner d tables (y := y) r hx.fst hr).natEq hs
  apply Fast.test hit
  · let I := {i : ι // test i = true}
    let π : I → ι := Subtype.val
    have agree (j : I) : t j.val = s j.val :=
      (sameOwner (y j.val) (t j.val) (s j.val)).mp (of_decide_eq_true j.property)
    apply (marker (q := q ∘ π) g d prep tables gate
      (fun j => fill g (y j.val) (s j.val) (v j.val)) (fun j => r j.val)
      (hx.reindex π) (hr.reindex π) ((hv.reindex π).congr (fun j =>
        congrArg unary (fill_rank g (y j.val) (s j.val) (t j.val) (v j.val) (agree j))))).congr
    intro j
    exact congrArg ((ring gate).rep (q j.val))
      (keep_eq (W := pool (g.z (q j.val).1)) (L := R (q j.val)) (agree j) _).symm
  · let I := {i : ι // test i = false}
    let π : I → ι := Subtype.val
    apply ((hx.trans ((ring gate).one.reindex q)).reindex π).congr
    intro j
    have h : (d (q j.val).1).owner (r j.val) ≠ s j.val :=
      mt (sameOwner (y j.val) (t j.val) (s j.val)).mpr (of_decide_eq_false j.property)
    exact congrArg ((ring gate).rep (q j.val))
      (keep_ne (W := pool (g.z (q j.val).1)) (L := R (q j.val)) h _).symm

private theorem collectFast {A : Type} {B : A → ℕ} {w : A → Bits}
    {L : A → Type} [∀ j, CommRing (L j)] (u : Offset.Scalar B w L) (z : ι → A)
    {m : ι → ℕ} (f : ∀ i, Fin (m i) → L (z i)) (value : ∀ i, L (z i))
    (hx : Fast (fun i => B (z i)) x (fun i => w (z i)))
    (hm : Fast (fun i => B (z i)) x (fun i => unary (m i)))
    (hf : Fast (fun j : Σ i, Fin (m i) => B (z j.1))
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => u.rep (z j.1) (f j.1 j.2)))
    (hv : ∀ i, (∏ j, f i j) = value i) :
    Fast (fun i => B (z i)) x (fun i => u.rep (z i) (value i)) :=
  ((u.pull z hx).prod f hm hf).congr fun i => congrArg (u.rep (z i)) (hv i)

include tables gate in
theorem fastWeight (s : ∀ i, SiteAt (q i).1) (v : ∀ i, Options (q i).1 (s i))
    (hx : Fast (fun i => T (q i)) x (fun i => input (q i)))
    (hs : Fast (fun i => T (q i)) x (fun i => unary (rank (ex (q i).1) (s i))))
    (hv : Fast (fun i => T (q i)) x (fun i => unary (rank (g.e (q i).1 (s i)) (v i)))) :
    Fast (fun i => T (q i)) x (fun i =>
      (ring gate).rep (q i) (reducedWeights (prep (q i).1) (g.z (q i).1)
        (mapAt (q i).1 (q i).2.val) (s i) (v i))) := by
  let m := fun i => (side (q i).1)^4 + pad (q i).1
  let f := fun i j => factor g d prep (q i) (s i) (v i) ((enum (q i).1).symm j)
  have hm : Fast (fun i => T (q i)) x (fun i => unary (m i)) :=
    numRows (y := fun i => (q i).1) hx.fst
  have z := Kernel.arg hm
  let π := fun j : Σ i, Fin (m i) => j.1
  have hf := fastFactor g d prep tables gate (q := q ∘ π)
    (fun j => s j.1) (fun j => v j.1) (fun j => (enum (q j.1).1).symm j.2)
    (z.fst.trans (hx.reindex π)) (z.fst.trans (hs.reindex π))
    (z.fst.trans (hv.reindex π)) (z.snd.congr fun j => by
      simp only [Function.comp_apply,π,Equiv.apply_symm_apply])
  exact collectFast (ring gate) q f (fun i => reducedWeights (prep (q i).1) (g.z (q i).1)
      (mapAt (q i).1 (q i).2.val) (s i) (v i)) hx hm hf
    (fun i => product g d prep (q i) (s i) (v i))
end Local

theorem weights (g : OffsetCatalog.Compiled) (d : ∀ y : Site, LayoutAt y)
    (prep : ∀ y, (d y).Prepared (allowed y)) (tables : Local.access d) (gate : G) :
    Fast (fun j : Local.WIndex => Size.T (side j.1.1))
      (fun j => pair (input j.1) (pair (unary (rank (ex j.1.1) j.2.1))
        (unary (rank (g.e j.1.1 j.2.1) j.2.2))))
      (fun j => (ring gate).rep j.1 (reducedWeights (prep j.1.1) (g.z j.1.1)
        (mapAt j.1.1 j.1.2.val) j.2.1 j.2.2)) := by
  let q := fun j : Local.WIndex => j.1
  let s := fun j : Local.WIndex => j.2.1
  let v := fun j : Local.WIndex => j.2.2
  have h := Fast.refl ((Local.base q).pair ((Local.siteSmall q s).pair (Local.optionSmall q g s v)))
  exact Local.fastWeight g d prep tables gate (q := q) s v h.fst h.snd.fst h.snd.snd

end
end Sudoku.Frontier.Offset.Seed

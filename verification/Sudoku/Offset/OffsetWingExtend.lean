import Sudoku.Offset.OffsetWingExtendIndex
import Sudoku.Offset.OffsetWingBase

/-! A bordered matrix query first tests both positions against the old
dimension. Only the new indices are decoded through the direction mask.
The other two blocks use the left factor and the negated right factor. -/
namespace Sudoku.Frontier.Offset.Wing
open SimplexCall Leaf
noncomputable section

variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)]
    {W : ι → Pool} {I A D : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (D i)]
    {r : Scalar B x K} {eo : ∀ i, Options (W i)}
    {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)} {ed : ∀ i, Order (D i)}
    {site : ∀ i, I i → (W i).X}
    {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}
    {U : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (D i) (K i)}
    {V : ∀ i, Matrix (D i) (I i ⊕ A i) (K i)}

private theorem readBlock
    (d : MatrixData r eo ei ea site M) (f : Factors r eo ei ea ed site U V)
    (hdim : Fast B x (fun i => unary (Fintype.card (I i))))
    (s : ∀ i, Finset (D i))
    (hs : Fast B x (fun i => List.ofFn (Rank.selected (s i) ∘ ed i)))
    (π : κ → ι) {y : κ → Bits} (hx : Fast (B ∘ π) y (x ∘ π))
    (a : ∀ j, Pick (W (π j)))
    (u v : ∀ j, (I (π j) ⊕ A (π j)) ⊕ ↥(s (π j)))
    (hu : Fast (B ∘ π) y (fun j => unary
      ((Rank.sum (Rank.sum (ei (π j)) (ea (π j))) (Rank.sub (ed (π j)) (s (π j)))).symm (u j)).val))
    (hv : Fast (B ∘ π) y (fun j => unary
      ((Rank.sum (Rank.sum (ei (π j)) (ea (π j))) (Rank.sub (ed (π j)) (s (π j)))).symm (v j)).val))
    (hc : Fast (B ∘ π) y (fun j => unary
      (Sum.elim (choice (eo (π j)) (site (π j)) (a j)) (fun _ => 0) (u j)))) :
    Fast (B ∘ π) y (fun j => r.rep (π j)
      (SimplexBorder.border (M (π j) (a j)) (U (π j) (a j)) (V (π j)) (s (π j)) (u j) (v j))) := by
  let old j := Rank.sum (ei (π j)) (ea (π j))
  let extra j := Rank.sub (ed (π j)) (s (π j))
  have hm := hx.trans ((Rank.sum_card hdim d.border).reindex π)
  have ht := hx.trans (hs.reindex π)
  apply Rank.sumCases old extra (z := u) hu hm
  · intro μ g p ep hp
    have hr : Fast (B ∘ π ∘ g) (y ∘ g)
        (fun k => unary (sumRank (ei (π (g k))) (ea (π (g k))) (p k))) :=
      hp.congr fun k => congrArg unary (Rank.sum_rank ..)
    have ha : Fast (B ∘ π ∘ g) (y ∘ g)
        (fun k => unary (choice (eo (π (g k))) (site (π (g k))) (a (g k)) (p k))) :=
      (hc.reindex g).congr fun k => by simp only [Function.comp_apply, ep, Sum.elim_inl]
    apply Rank.sumCases (fun k => old (g k)) (fun k => extra (g k)) (z := fun k => v (g k)) (hv.reindex g) (hm.reindex g)
    · intro ν l q eq hq
      have hj : Fast (B ∘ π ∘ g ∘ l) (y ∘ g ∘ l)
          (fun i => unary (sumRank (ei (π (g (l i)))) (ea (π (g (l i)))) (q i))) :=
        hq.congr fun i => congrArg unary (Rank.sum_rank ..)
      have arg := (hx.reindex (g ∘ l)).pair ((hr.reindex l).pair ((ha.reindex l).pair hj))
      apply (arg.trans (d.entry.reindex fun i : ν => ⟨π (g (l i)),a (g (l i)),p (l i),q i⟩)).congr
      intro i
      simp only [Function.comp_apply, ep, eq]
      rfl
    · intro ν l q eq hq
      have hj := Rank.sub_decode (fun i => ed (π (g (l i)))) (fun i => s (π (g (l i))))
        (ht.reindex (g ∘ l)) q hq
      have arg := (hx.reindex (g ∘ l)).pair ((hr.reindex l).pair ((ha.reindex l).pair hj))
      apply (arg.trans (f.left.reindex fun i : ν => ⟨π (g (l i)),a (g (l i)),p (l i),(q i).val⟩)).congr
      intro i
      simp only [Function.comp_apply, ep, eq]
      rfl
  · intro μ g p ep hp
    have hr := Rank.sub_decode (fun k => ed (π (g k))) (fun k => s (π (g k))) (ht.reindex g) p hp
    apply Rank.sumCases (fun k => old (g k)) (fun k => extra (g k)) (z := fun k => v (g k)) (hv.reindex g) (hm.reindex g)
    · intro ν l q eq hq
      have hj : Fast (B ∘ π ∘ g ∘ l) (y ∘ g ∘ l)
          (fun i => unary (sumRank (ei (π (g (l i)))) (ea (π (g (l i)))) (q i))) :=
        hq.congr fun i => congrArg unary (Rank.sum_rank ..)
      have arg := (hx.reindex (g ∘ l)).pair ((hr.reindex l).pair hj)
      let z := r.pull (π ∘ g ∘ l) (hx.reindex (g ∘ l))
      have value := arg.trans (f.right.reindex fun i : ν => ⟨π (g (l i)),(p (l i)).val,q i⟩)
      apply (z.sub (a := fun _ => 0)
        (b := fun i => V (π (g (l i))) (p (l i)).val (q i)) z.zero value).congr
      intro i
      simp only [Function.comp_apply, ep, eq, zero_sub]
      rfl
    · intro ν l q eq _
      apply ((hx.trans (r.zero.reindex π)).reindex (g ∘ l)).congr
      intro i
      simp only [Function.comp_apply, ep, eq]
      rfl

theorem extend
    (d : MatrixData r eo ei ea site M) (f : Factors r eo ei ea ed site U V)
    (hdim : Fast B x (fun i => unary (Fintype.card (I i))))
    (s : ∀ i, Finset (D i))
    (hs : Fast B x (fun i => List.ofFn (Rank.selected (s i) ∘ ed i))) :
    MatrixData (A := fun i => A i ⊕ ↥(s i)) r eo ei
      (fun i => Border.aux (ea i) (ed i) (s i)) site
      (fun i a => SimplexBorderPair.extend (M i a) (U i a) (V i) (s i)) := by
  have hb := Rank.sum_card d.border (Rank.sub_card ed s hs)
  refine ⟨hb, ?_⟩
  let J := AskMat W I (fun i => A i ⊕ ↥(s i))
  let π (j : J) := j.1
  let e i := Border.aux (ea i) (ed i) (s i)
  let a (j : J) := j.2.1
  let u (j : J) := j.2.2.1
  let v (j : J) := j.2.2.2
  let ix i := (Equiv.sumAssoc (I i) (A i) ↥(s i)).symm
  let w (j : J) := pair (x (π j)) (pair (unary (sumRank (ei (π j)) (e (π j)) (u j)))
      (pair (unary (choice (eo (π j)) (site (π j)) (a j) (u j)))
        (unary (sumRank (ei (π j)) (e (π j)) (v j)))))
  have hm := Rank.sum_card hdim hb
  have hu := ExtendIndex.pos_bound π ei e hm u
  have hv := ExtendIndex.pos_bound π ei e hm v
  have hc := ExtendIndex.digit_bound d π a u
  have hw : Fast (B ∘ π) w w := Fast.refl ((hdim.1.reindex π).pair (hu.pair (hc.pair hv)))
  exact readBlock d f hdim s hs π hw.fst a (fun j => ix (π j) (u j)) (fun j => ix (π j) (v j))
    (hw.snd.fst.congr fun _ => congrArg unary (ExtendIndex.pos ..))
    (hw.snd.snd.snd.congr fun _ => congrArg unary (ExtendIndex.pos ..))
    (hw.snd.snd.fst.congr fun _ => congrArg unary (ExtendIndex.digit ..))

end
end Sudoku.Frontier.Offset.Wing

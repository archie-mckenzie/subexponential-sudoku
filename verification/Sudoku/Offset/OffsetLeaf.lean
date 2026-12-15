import Sudoku.Offset.OffsetLeafWeight
import Sudoku.Offset.OffsetDetLeafMat
import Sudoku.Offset.OffsetDetDigits

/-! Terminal evaluation of the join with two determinants and a shared
choice vector. Only the product of the active menu sizes needs to fit
the working envelope. No iteration over the ambient assignment type
is used by the compiled program. -/
namespace Sudoku.Frontier.Offset.Leaf
open SimplexCall Finset
open scoped Classical
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  {W : ι → Pool} {I A C : ι → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (C i)]
  {r : Scalar B x K} {ex : ∀ i, Sites (W i)} {eo : ∀ i, Options (W i)}
  {ei : ∀ i, Order (I i)} {ea : ∀ i, Order (A i)} {ec : ∀ i, Order (C i)}
  {s : ∀ i, Finset (W i).X} {site : ∀ i, I i → (W i).X}
  {t : ∀ i j, (W i).OptionAt j → K i}
  {M : ∀ i, Pick (W i) → Matrix (I i ⊕ A i) (I i ⊕ A i) (K i)}
  {N : ∀ i, Pick (W i) → Matrix (I i ⊕ C i) (I i ⊕ C i) (K i)}
  (d : Data r ex eo ei s site t) (hm : MatrixData r eo ei ea site M)
  (hn : MatrixData r eo ei ec site N)
  (mem : ∀ i j, site i j ∈ s i)

include d hm hn mem in
theorem evalTerm (a : ∀ i, Pick (W i))
    (ha : Fast B x (fun i => tuple (ex i) (eo i) (s i) (a i))) :
    r.Has (fun i =>
      weight (s i) (t i) (a i) * (M i (a i)).det * (N i (a i)).det) :=
  r.mul (r.mul (weightsFast d a ha) (determinant d hm mem a ha)) (determinant d hn mem a ha)

include d hm hn mem in
theorem solve (hs : Small B (fun i => (live (W i) (s i)).card)) :
    r.Has (fun i => SimplexCall.join (s i) (t i) (M i) (N i)) := by
  let m i := width (ex i) (s i)
  let n i := ∏ j, m i j
  let e (i : ι) : Fin (n i) ≃ ↥(live (W i) (s i)) :=
    (decode (m i)).trans (encode (ex i) (eo i) (s i)).symm
  let term i (a : Pick (W i)) := weight (s i) (t i) a * (M i a).det * (N i a).det
  have small : Small B n := hs.mono fun i => (width_total (ex i) (s i)).le
  have pos : ∀ i j, 0 < m i j := fun i => width_pos (ex i) (s i)
  have count : Fast B x (fun i => unary (n i)) := product m pos small d.count (widths d)
  suffices out : r.Has (fun i => ∑ v, term i (e i v).val) by
    apply out.congr
    intro i
    have e' := Equiv.sum_comp (e i) (fun a => term i a.val)
    exact congrArg (r.rep i) (e'.trans (sum_attach (live (W i) (s i)) (term i)))
  apply r.sum (fun i v => term i (e i v).val) count
  let J := Σ i, Fin (n i)
  let f : J → ι := Sigma.fst
  have w := Scalar.extendFin count
  let d' := d.pull f w.fst
  have hv := digits (n := fun j => Fintype.card (W (f j)).X) (fun j => m (f j))
    (fun j => pos (f j)) (small.reindex f) d'.count (widths d')
    (a := fun j => j.2) w.snd
  let a (j : J) := (e j.1 j.2).val
  have ha := hv.congr (z := fun j => tuple (ex j.1) (eo j.1) (s j.1) (a j))
    fun j => tuple_eq (ex j.1) (eo j.1) (s j.1) _
  exact evalTerm d' (hm.pull f w.fst) (hn.pull f w.fst) (fun j => mem (f j)) a ha

end
end Sudoku.Frontier.Offset.Leaf

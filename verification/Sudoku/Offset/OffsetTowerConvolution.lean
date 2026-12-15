import Sudoku.Offset.OffsetTowerDigits
import Sudoku.Offset.OffsetScalarOps
import Sudoku.Offset.OffsetJetBase

/-! Convolution of flattened coefficient arrays, for an input-dependent
number of radices. The index test excludes subtractions that borrow from
another digit. One loop over the output addresses and one inner sum suffice. -/
namespace Sudoku.Frontier.Offset.Tower

noncomputable def convol {K : Type} [CommRing K] (hs : List ℕ)
    (a b : Fin hs.prod → K) (j : Fin hs.prod) :=
  ∑ q : Fin (j.val+1), if ok hs q.val j.val then
    a ⟨q.val, by omega⟩ * b ⟨j.val-q.val, by omega⟩ else 0

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {hs : ι → List ℕ}
    {K : ι → Type} [∀ i, CommRing (K i)]

theorem convol_at (r : Scalar B x K)
    (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (a b : ∀ i, Fin (hs i).prod → K i)
    (ha : Fast B x (fun i => vec (hs i).prod (fun j => r.rep i (a i j))))
    (hb : Fast B x (fun i => vec (hs i).prod (fun j => r.rep i (b i j))))
    (j : ∀ i, Fin (hs i).prod) (hj : Fast B x (fun i => unary (j i).val)) :
    r.Has (fun i => convol (hs i) (a i) (b i) (j i)) := by
  have ht := hj.add (Fast.const hj.1 (unary 1))
  let I := Σ i, Fin ((j i).val+1)
  let f : I → ι := Sigma.fst
  let left : ∀ u : I, Fin (hs (f u)).prod :=
    fun u => ⟨u.2.val, Nat.lt_of_lt_of_le u.2.isLt (j u.1).isLt⟩
  let right : ∀ u : I, Fin (hs (f u)).prod :=
    fun u => ⟨(j u.1).val-u.2.val, (Nat.sub_le _ _).trans_lt (j u.1).isLt⟩
  have inp := Scalar.extendFin ht
  let s := r.pull f inp.fst
  have idx := inp.fst.trans (hj.reindex f)
  have l : s.Has (fun u => a (f u) (left u)) :=
    Fast.get (n := fun u : I => (hs (f u)).prod)
      (f := fun u k => r.rep (f u) (a (f u) k)) (j := left)
      (inp.fst.trans (ha.reindex f)) inp.snd
  have h : s.Has (fun u => b (f u) (right u)) :=
    Fast.get (n := fun u : I => (hs (f u)).prod)
      (f := fun u k => r.rep (f u) (b (f u) k)) (j := right)
      (inp.fst.trans (hb.reindex f)) (idx.sub inp.snd)
  have test := ok_fast (hs := hs ∘ f) (q := fun u : I => u.2.val)
    (j := fun u => (j (f u)).val) (inp.fst.trans (len.reindex f))
    (inp.fst.trans (tab.reindex f)) inp.snd idx
  apply r.sum (fun i k => if ok (hs i) k.val (j i).val then
    a i (left ⟨i,k⟩) * b i (right ⟨i,k⟩) else 0) ht
  apply (test.cond (s.mul l h) s.zero).congr
  intro u
  change (if ok (hs u.1) u.2.val (j u.1).val then _ else _) = _
  split <;> rfl

theorem convol_fast (r : Scalar B x K)
    (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (size : Fast B x (fun i => unary (hs i).prod))
    (a b : ∀ i, Fin (hs i).prod → K i)
    (ha : Fast B x (fun i => vec (hs i).prod (fun j => r.rep i (a i j))))
    (hb : Fast B x (fun i => vec (hs i).prod (fun j => r.rep i (b i j)))) :
    Fast B x (fun i => vec (hs i).prod (fun j => r.rep i (convol (hs i) (a i) (b i) j))) := by
  apply Fast.vec (fun i j => r.rep i (convol (hs i) (a i) (b i) j)) size
  let I := Σ i, Fin (hs i).prod
  let f : I → ι := Sigma.fst
  have inp := Scalar.extendFin size
  exact convol_at (hs := hs ∘ f) (r.pull f inp.fst)
    (inp.fst.trans (len.reindex f)) (inp.fst.trans (tab.reindex f))
    (fun u => a (f u)) (fun u => b (f u))
    (inp.fst.trans (ha.reindex f)) (inp.fst.trans (hb.reindex f))
    Sigma.snd inp.snd

end Sudoku.Frontier.Offset.Tower

import Sudoku.Offset.OffsetTowerRep
import Sudoku.Offset.OffsetTowerReshape
import Sudoku.Offset.OffsetTowerConvolution

/-! The representation at the program boundary is a nested table of
coefficients. Within one arithmetic operation a single flat table is
enough even when the number of Taylor levels depends on the input. -/
namespace Sudoku.Frontier.Offset.Tower
open SimplexModArrays (Machine tower)
attribute [local instance] SimplexModArrays.Tower.ring
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
  (r : Scalar B x K) (M : ∀ i, Machine (K i)) {hs : ι → List ℕ}

abbrev Elem (hs : ι → List ℕ) (i : ι) := (tower (M i) (hs i)).scalar
abbrev repr (hs : ι → List ℕ) (i : ι) := rep (M i) (r.rep i) (hs i)
abbrev Has (hs : ι → List ℕ) (z : ∀ i, Elem M hs i) :=
  Fast B x (fun i => repr r M hs i (z i))

variable (p : Plan B x hs)
  {z w : ∀ i, Elem M hs i}

private theorem word_size (z : ∀ i, Elem M hs i) :
    Small (fun j : ι × ℕ => B j.1)
      (fun j => (words (M j.1) (r.rep j.1) (hs j.1) (z j.1) j.2).length) := by
  obtain ⟨d,h⟩ := r.size
  refine ⟨d, fun j => ?_⟩
  change (words (M j.1) (r.rep j.1) (hs j.1) (z j.1) j.2).length ≤ (B j.1+2)^d
  unfold words
  split
  next hq => exact h ⟨j.1, pack (M j.1) (hs j.1) (z j.1) ⟨j.2,hq⟩⟩
  next => exact Nat.zero_le _

include p in
theorem rep_size :
    Small (fun j : Σ i, Elem M hs i => B j.1) (fun j => (repr r M hs j.1 j.2).length) := by
  obtain ⟨d,h⟩ := r.size
  let I := Σ i, Elem M hs i
  refine ((p.sz.mul ((Small.mkPow B d).add (.const B 1))).reindex
    (fun j : I => j.1)).mono ?_
  intro j
  rw [repr,rep_eq]
  apply (Nat.le_succ _).trans
  apply tree_size (A := (B j.1 + 2)^d)
  intro q
  rw [words]
  split
  next hq => exact h ⟨j.1, pack (M j.1) (hs j.1) j.2 ⟨q,hq⟩⟩
  next => exact Nat.zero_le _

include p in
theorem flat (z : ∀ i, Elem M hs i) :
    Has r M hs z ↔ Fast B x (fun i =>
      vec (hs i).prod (fun j => r.rep i (pack (M i) (hs i) (z i) j))) := by
  have e := p.flat_iff (f:=fun i => words (M i) (r.rep i) (hs i) (z i)) (word_size r M z)
  simpa only [Has,repr,rep_eq,linear,words_fin] using e

include p in
theorem zero : Has r M hs (fun _ => 0) := by
  apply (flat r M p _).mpr
  apply Fast.vec (fun i j => r.rep i (pack (M i) (hs i) 0 j)) p.total
  have u := Scalar.extendFin p.total
  exact (u.fst.trans (r.zero.reindex Sigma.fst)).congr fun i => by rw [pack_zero]; rfl

include p in
theorem one : Has r M hs (fun _ => 1) := by
  apply (flat r M p _).mpr
  apply Fast.vec (fun i j => r.rep i (pack (M i) (hs i) 1 j)) p.total
  have u := Scalar.extendFin p.total
  have c := u.snd.natEq (Fast.const u.1 (unary 0))
  have a := u.fst.trans (r.one.reindex Sigma.fst)
  have b := u.fst.trans (r.zero.reindex Sigma.fst)
  refine (c.cond a b).congr fun t => ?_
  simp only [pack_one,decide_eq_true_eq,Function.comp_apply]
  split <;> rfl

include p in
private theorem pointwise
    (op : ∀ i, K i → K i → K i)
    (fast : Fast (fun u : Arguments K => B u.1) (operands x r.rep)
      (fun u => r.rep u.1 (op u.1 u.2.1 u.2.2)))
    (a : ∀ i, Elem M hs i)
    (hz : Has r M hs z) (hw : Has r M hs w)
    (eq : ∀ i j, pack (M i) (hs i) (a i) j =
      op i (pack (M i) (hs i) (z i) j) (pack (M i) (hs i) (w i) j)) :
    Has r M hs a := by
  apply (flat r M p _).mpr
  apply Fast.vec (fun i j => r.rep i (pack (M i) (hs i) (a i) j)) p.total
  let I := Σ i, Fin (hs i).prod
  let π : I → ι := Sigma.fst
  have u := Scalar.extendFin p.total
  let v (c : ∀ i, Elem M hs i) (j : I) := pack (M j.1) (hs j.1) (c j.1) j.2
  have val (c : ∀ i, Elem M hs i) (hc : Has r M hs c) :
      Fast (B ∘ π) (fun j => pair (x j.1) (unary j.2.val))
        (fun j => r.rep j.1 (v c j)) :=
    Fast.get (n:=fun j : I => (hs j.1).prod) (j:=fun j : I => j.2)
      (f:=fun j k => r.rep j.1 (pack (M j.1) (hs j.1) (c j.1) k))
      (u.fst.trans (((flat r M p c).mp hc).reindex π)) u.snd
  let args : I → Arguments K := fun j => ⟨j.1,v z j,v w j⟩
  exact ((u.fst.pair ((val z hz).pair (val w hw))).trans
    (fast.reindex args)).congr fun j => congrArg (r.rep j.1) (eq j.1 j.2).symm

include p in
theorem add (hz : Has r M hs z) (hw : Has r M hs w) :
    Has r M hs (fun i => z i + w i) :=
  pointwise r M p (fun _ => (· + ·)) r.plus _ hz hw (fun i j => pack_add (M i) _ _ _ j)

include p in
theorem sub (hz : Has r M hs z) (hw : Has r M hs w) :
    Has r M hs (fun i => z i - w i) :=
  pointwise r M p (fun _ => (· - ·)) r.minus _ hz hw (fun i j => pack_sub (M i) _ _ _ j)

include p in
theorem mul (hz : Has r M hs z) (hw : Has r M hs w) :
    Has r M hs (fun i => z i * w i) := by
  apply (flat r M p _).mpr
  have h := convol_fast r p.len p.tab p.total (fun i => pack (M i) (hs i) (z i))
    (fun i => pack (M i) (hs i) (w i)) ((flat r M p _).mp hz) ((flat r M p _).mp hw)
  refine h.congr fun i => congrArg (vec (hs i).prod) ?_
  funext j
  exact congrArg (r.rep i) (pack_mul (M i) _ _ _ j).symm

end
end Sudoku.Frontier.Offset.Tower

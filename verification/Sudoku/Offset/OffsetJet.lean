import Sudoku.Offset.OffsetJetBase
import Sudoku.Offset.OffsetScalarOps

/-! The Taylor operations compile to fixed code even with varying precision.
The inner sum reads only the two coefficients used by each summand. -/
namespace Sudoku.Frontier.Offset.Scalar
open SimplexJets SimplexJetArrays
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K) {n : ι → ℕ} (hn : Fast B x (fun i => unary (n i)))
variable {z w : ∀ i, Jet (K i) (n i)}

theorem jetConvolution (hz : r.JetHas n z) (hw : r.JetHas n w)
    {j : ∀ i, Fin (n i)} (hj : Fast B x (fun i => unary (j i).val)) :
    r.Has (fun i => convolution (pack (z i)) (pack (w i)) (j i)) := by
  have ht := hj.add (Fast.const hj.1 (unary 1))
  let I := Σ i, Fin ((j i).val + 1)
  let f : I → ι := Sigma.fst
  let lo : ∀ u : I, Fin (n (f u)) :=
    fun u => ⟨u.2.val, Nat.lt_of_lt_of_le u.2.isLt (j u.1).isLt⟩
  let hi : ∀ u : I, Fin (n (f u)) :=
    fun u => ⟨(j u.1).val - u.2.val, (Nat.sub_le _ _).trans_lt (j u.1).isLt⟩
  have inp := extendFin ht
  let s := r.pull f inp.fst
  have a := s.jetGet (n := n ∘ f) (z := fun u => z (f u)) (j := lo)
    (inp.fst.trans (hz.reindex f)) inp.snd
  have b := s.jetGet (n := n ∘ f) (z := fun u => w (f u)) (j := hi)
    (inp.fst.trans (hw.reindex f)) ((inp.fst.trans (hj.reindex f)).sub inp.snd)
  exact r.sum (fun i k => pack (z i) (lo ⟨i,k⟩) * pack (w i) (hi ⟨i,k⟩)) ht (s.mul a b)

include hn in
theorem jetMul (hz : r.JetHas n z) (hw : r.JetHas n w) :
    r.JetHas n (fun i => z i * w i) := by
  apply Fast.vec (fun i t => r.rep i (pack (z i * w i) t)) hn
  let I := Σ i, Fin (n i)
  let f : I → ι := Sigma.fst
  have input := extendFin hn
  let s := r.pull f input.fst
  let j : ∀ u : I, Fin (n (f u)) := Sigma.snd
  exact (s.jetConvolution (n := n ∘ f) (z := fun u => z (f u)) (w := fun u => w (f u)) (j := j)
    (input.fst.trans (hz.reindex f)) (input.fst.trans (hw.reindex f)) input.snd).congr
      fun i => by rw [pack_mul]; rfl

include hn in
private theorem arguments :
    Fast (fun u : Arguments (fun i => Jet (K i) (n i)) => B u.1)
      (operands x (r.jetRep n)) (operands x (r.jetRep n)) := by
  let I := Arguments (fun i => Jet (K i) (n i))
  have a := (r.jetSize hn).reindex fun j : I => ⟨j.1,j.2.1⟩
  have b := (r.jetSize hn).reindex fun j : I => ⟨j.1,j.2.2⟩
  exact Fast.refl ((hn.1.reindex (fun u : I => u.1)).pair (a.pair b))

def jet : Scalar B x (fun i => Jet (K i) (n i)) where
  rep := r.jetRep n
  size := r.jetSize hn
  zero := (r.jetLift hn (a := fun _ => 0) r.zero).congr fun _ => by simp only [map_zero]
  one := (r.jetLift hn (a := fun _ => 1) r.one).congr fun _ => by simp only [map_one]
  plus := by
    let I := Arguments (fun i => Jet (K i) (n i))
    let f : I → ι := Sigma.fst
    have inp := r.arguments hn
    exact (r.pull f inp.fst).jetAdd (n := n ∘ f) (z := fun u => u.2.1) (w := fun u => u.2.2)
      (inp.fst.trans (hn.reindex f)) inp.snd.fst inp.snd.snd
  minus := by
    let I := Arguments (fun i => Jet (K i) (n i))
    let f : I → ι := Sigma.fst
    have inp := r.arguments hn
    exact (r.pull f inp.fst).jetSub (n := n ∘ f) (z := fun u => u.2.1) (w := fun u => u.2.2)
      (inp.fst.trans (hn.reindex f)) inp.snd.fst inp.snd.snd
  times := by
    let I := Arguments (fun i => Jet (K i) (n i))
    let f : I → ι := Sigma.fst
    have inp := r.arguments hn
    exact (r.pull f inp.fst).jetMul (n := n ∘ f) (z := fun u => u.2.1) (w := fun u => u.2.2)
      (inp.fst.trans (hn.reindex f)) inp.snd.fst inp.snd.snd

theorem coeff {j : ∀ i, Fin (n i)} (hz : (r.jet hn).Has z)
    (hj : Fast B x (fun i => unary (j i).val)) : r.Has (fun i => pack (z i) (j i)) :=
  r.jetGet (n := n) (z := z) (j := j) hz hj

theorem lift {a : ∀ i, K i} (ha : r.Has a) :
    (r.jet hn).Has (fun i => algebraMap (K i) (Jet (K i) (n i)) (a i)) :=
  r.jetLift hn ha

theorem eps : (r.jet hn).Has (fun i => SimplexJets.eps (K i) (n i)) :=
  r.jetEps hn

end
end Sudoku.Frontier.Offset.Scalar

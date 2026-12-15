import Sudoku.Offset.OffsetDetEliminate
import Sudoku.Offset.OffsetJet

/-! Uniform bit-program implementation of a commutative ring determinant.
The algorithm forms a Taylor extension of one greater than the matrix
dimension, performs division-free elimination and reads the top coefficient.
Inputs can include the zero-dimensional matrix and rings with zero divisors. -/
namespace Sudoku.Frontier.Offset.Scalar
open SimplexJetDet SimplexJets SimplexJetArrays

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n H : ι → ℕ}
  {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K)

theorem liftMatrix (hh : Fast B x (fun i => unary (H i)))
    (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => matBits (r.rep i) (M i))) :
    Fast B x (fun i => matBits ((r.jet hh).rep i)
      ((M i).map (algebraMap (K i) (Jet (K i) (H i))))) := by
  apply Fast.matrix _ _ hn
  intro κ f y u v h hu hv
  let p := r.pull f h
  have e : p.Has (fun j => M (f j) (u j) (v j)) :=
    Fast.matGet (M := fun j => M (f j)) (e := fun j => r.rep (f j))
      (u := u) (v := v) (h.trans (hm.reindex f)) hu hv
  exact p.lift (h.trans (hh.reindex f)) e

private theorem read_top {L I : Type} [CommRing L] [Fintype I] [DecidableEq I]
    (M : Matrix I I L) (m : ℕ) (h : m = Fintype.card I) :
    SimplexJets.coeff (1 + SimplexJets.eps L (m+1) •
      M.map (algebraMap L (Jet L (m+1)))).det m = M.det := by
  subst m
  exact top_jet M

private theorem recover {L : Type} [CommRing L] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) L) :
    pack (eliminate (SimplexJets.eps L (m+1)) (m+1) m
      (M.map (algebraMap L (Jet L (m+1))))).1 (Fin.last m) = M.det := by
  rw [eliminate_eq _ _ (eps_pow L (m+1))]
  exact read_top M m (Fintype.card_fin m).symm

theorem det (M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => vec (n i) (fun j => vec (n i) (fun k =>
      r.rep i (M i j k))))) :
    r.Has (fun i => (M i).det) := by
  have hh := hn.add (Fast.const hn.1 (unary 1))
  let A := fun i => (M i).map (algebraMap (K i) (Jet (K i) (n i+1)))
  have hA := r.liftMatrix hh M hn hm
  have h := (r.jet hh).eliminateFast (r.eps hh) hh A hn hA
  exact (r.coeff hh (j := fun i => Fin.last (n i)) h hn).congr
    (fun i => congrArg (r.rep i) (recover (M i)))

theorem detEquiv {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (e : ∀ i, Fin (n i) ≃ I i)
    (M : ∀ i, Matrix (I i) (I i) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => vec (n i) (fun j => vec (n i) (fun k =>
      r.rep i (M i (e i j) (e i k)))))) :
    r.Has (fun i => (M i).det) :=
  (r.det (fun i => (M i).submatrix (e i) (e i)) hn hm).congr
    fun i => congrArg (r.rep i) (Matrix.det_submatrix_equiv_self (e i) (M i))

end Sudoku.Frontier.Offset.Scalar

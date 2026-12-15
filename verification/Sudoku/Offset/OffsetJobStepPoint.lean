import Sudoku.Offset.OffsetJobStepBase
import Sudoku.Offset.OffsetHermiteSpecialize
import Sudoku.Offset.SimplexCallDegree
import Sudoku.Offset.SimplexCallExplicit

/-! At each interpolation point the specialized data are obtained with
ring homomorphisms. The degree estimate and the origin identity concern
only the mathematical polynomial used to justify reconstruction. -/
namespace Sudoku.Frontier.Offset.Runner.Job
open SimplexCall SimplexRate SimplexSize Polynomial
open scoped Classical
noncomputable section
variable {s v : ℕ} (a : Job (s+1) (v+1))

abbrev motion := Hermite.motionData a.p.modulus a.d
abbrev slide := Hermite.slideData a.p.modulus a.d a.p.k

def poly : a.K[X] := join a.route.active (fun i x => C (a.t i x))
  (deform a.route a.d a.p.k a.motion a.slide a.L)
  (deform a.route a.d a.p.k a.motion a.slide a.R)

theorem degree : a.poly.natDegree < (v+1)*a.H := by
  have hk : 0 < a.p.k := a.lev.toLarge.kpos
  have hw : ∀ p j, (a.slide p j).natDegree ≤ SimplexSize.R a.p.k * r a.p.k :=
    fun p j => (Hermite.slideData_spec (a.p.embed a.hs) a.d a.p.k a.lev.hv hk p j).1.trans
      (Nat.mul_le_mul_left _ (a.group j))
  have hd : Fintype.card a.I = m a.p.k a.p.n s :=
    (Fintype.card_congr a.route.col).trans a.lev.size.symm
  have hh : a.p.k ≤ SimplexSize.R a.p.k * r a.p.k := Nat.le_mul_of_pos_right _ (by unfold r; omega)
  refine (join_degree a.route a.d a.p.k a.motion a.slide a.t a.L a.R hk hh
    (fun i => Hermite.motion_deg a.p.modulus i (a.d.a i)) hw
    (fun _ e => a.lev.minor (e.trans hd.le))).trans_lt ?_
  rw [← two_mul]
  exact a.lev.order_lt

theorem origin : a.poly.eval 0 = a.value :=
  join_zero a.t a.fl a.fr a.motion a.slide
    (fun i => Hermite.motion_zero a.p.modulus i (a.d.a i))
    (fun p j => (Hermite.slideData_spec (a.p.embed a.hs) a.d a.p.k
      a.lev.hv a.lev.toLarge.kpos p j).2)

abbrev specialized (i : Fin (v+1)) := Hermite.dataAt a.p.modulus a.d a.p.k a.H i
abbrev lifted (x : a.p.W.X) (z : a.p.W.OptionAt x) :=
  algebraMap a.K a.Jet (a.t x z)
abbrev leftAt (i : Fin (v+1)) := Hermite.matrixAt a.p.modulus a.route a.d a.p.k a.H i a.L
abbrev rightAt (i : Fin (v+1)) := Hermite.matrixAt a.p.modulus a.route a.d a.p.k a.H i a.R

theorem point (i : Fin (v+1)) : SimplexJets.jet a.H (Hermite.point a.K i) a.poly =
    join a.route.active a.lifted (a.leftAt i) (a.rightAt i) :=
  Hermite.joinAt a.p.modulus a.route a.d a.p.k a.H i a.t a.L a.R

theorem fitL (i : Fin (v+1)) : Fits a.route (a.specialized i) a.p.k (a.leftAt i) :=
  Hermite.matrixAt_fit a.p.modulus a.d a.p.k a.H i a.fl

theorem fitR (i : Fin (v+1)) : Fits a.route (a.specialized i) a.p.k (a.rightAt i) :=
  Hermite.matrixAt_fit a.p.modulus a.d a.p.k a.H i a.fr

def factorsL (i : Fin (v+1)) :=
  (a.fitL i).factors a.lev.toLarge.kpos i (SimplexJets.eps a.K a.H)
    (Hermite.dataAt_first (a.p.embed a.hs) a.d a.p.k a.H i a.lev.hv)
    (Hermite.dataAt_flat (a.p.embed a.hs) a.d a.p.k a.H i a.lev.hv a.lev.toLarge.kpos)

def factorsR (i : Fin (v+1)) :=
  (a.fitR i).factors a.lev.toLarge.kpos i (SimplexJets.eps a.K a.H)
    (Hermite.dataAt_first (a.p.embed a.hs) a.d a.p.k a.H i a.lev.hv)
    (Hermite.dataAt_flat (a.p.embed a.hs) a.d a.p.k a.H i a.lev.hv a.lev.toLarge.kpos)

end
end Sudoku.Frontier.Offset.Runner.Job

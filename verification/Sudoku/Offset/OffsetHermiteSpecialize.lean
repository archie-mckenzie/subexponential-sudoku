import Sudoku.Offset.OffsetHermiteSlide
import Sudoku.Offset.SimplexCallLift
import Sudoku.Offset.SimplexCallChange
import Sudoku.Offset.SimplexCallLocal

/-! Specialize the small scalar motions before forming the packet kernels.
The inherited entries lift as constants. A row lookup can always use
the base assignment away from the row's own site. -/
namespace Sudoku.Frontier.Offset.Hermite
open SimplexCall SimplexJets OffsetModuli Polynomial
open scoped Classical
noncomputable section

variable {W : Pool} {K I A B P F : Type} [CommRing K]
  {u j v h S J : ℕ} (m : ℕ)
  (φ : ZMod (modulus u j) →+* K)
  (r : Route W I P F v h S J) (d : Data K P F v h) (R H : ℕ) (i : Fin v)
  (t : ∀ x, W.OptionAt x → K) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
  (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)

def motionData (k : Fin v) := motion m k (d.a k)
def slideData (p : P) (g : Fin h) :=
  slide m R (fun l => decide (d.g l = g)) (d.v p) (d.w p g)
def atPoint (K : Type) [CommRing K] (H : ℕ) (i : Fin v) :
    K[X] →+* Jet K H := (jet H (point K i)).toRingHom

include φ in
theorem slideData_spec (hv : v ≤ u)
    (hr : 0 < R) (p : P) (g : Fin h) :
    (slideData (modulus u j) d R p g).natDegree ≤ R * Fintype.card {l // d.g l = g} ∧
    (slideData (modulus u j) d R p g).eval 0 = d.w p g := by
  have e := slide_spec φ hv hr (fun l => decide (d.g l = g)) (d.v p) (d.w p g)
  refine ⟨?_,e.2.1⟩
  simpa only [slideData, decide_eq_true_eq, Fintype.card_subtype] using e.1

theorem constantAt (H : ℕ) (i : Fin v) (x : K) :
    atPoint K H i (C x) = algebraMap K (Jet K H) x := jet_C H _ x

/-- Apply the node to the motion and translation, leaving all the large
matrix operations to the truncated coefficient ring. -/
def dataAt : Data (Jet K H) P F v h where
  U := d.U.map (algebraMap K (Jet K H))
  g := d.g
  a := fun j => atPoint K H i (motionData m d j)
  v := fun p j => algebraMap K (Jet K H) (d.v p j)
  w := fun p j => atPoint K H i (slideData m d R p j)

theorem specialize_data :
    (d.lift (motionData m d) (slideData m d R)).change (atPoint K H i) = dataAt m d R H i := by
  have U : (d.U.map C).map (atPoint K H i) = d.U.map (algebraMap K (Jet K H)) := by
    ext p q
    exact constantAt H i _
  have mask : (fun p => atPoint K H i ∘ C ∘ d.v p) =
      (fun p j => algebraMap K (Jet K H) (d.v p j)) := by
    exact funext fun p => funext fun j => constantAt H i _
  simp only [Data.lift, Data.change, dataAt, U, mask]
  rfl

theorem specialize_kernel (S J : ℕ) :
    ((d.lift (motionData m d) (slideData m d R)).mat S J R).map (atPoint K H i) =
      (dataAt m d R H i).mat S J R := by
  rw [Data.map_mat, specialize_data]

def matrixAt (a : Pick W) :=
  SimplexCall.update ((M a).map (algebraMap K (Jet K H)))
    (((dataAt m d R H i).mat S J R).submatrix (r.addr a) r.col)

theorem specialize_matrix (a : Pick W) :
    (deform r d R (motionData m d) (slideData m d R) M a).map (atPoint K H i) =
      matrixAt m r d R H i M a := by
  apply Matrix.ext
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e := specialize_kernel m d R H i S J
      exact congrFun (congrFun e (r.addr a x)) (r.col y)
    | inr y => exact constantAt H i _
  | inr x => cases y <;> exact constantAt H i _

theorem matrixAt_fit {r : Route W I P F v h S J}
    {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K} (hm : Fits r d R M) :
    Fits r (dataAt m d R H i) R (matrixAt m r d R H i M) := by
  have h := (hm.deform (motionData m d) (slideData m d R)).change (atPoint K H i)
  simp only [specialize_data,specialize_matrix] at h
  exact h

include φ in
theorem dataAt_first (hv : v ≤ u) :
    eps K H ∣ (dataAt (modulus u j) d R H i).a i := motion_first φ hv H i _

include φ in
theorem dataAt_flat (hv : v ≤ u) (hr : 0 < R) (p : P) :
    eps K H ^ R ∣ (dataAt (modulus u j) d R H i).v p i -
      (dataAt (modulus u j) d R H i).w p (d.g i) :=
  slide_flat φ hv hr (fun l => decide (d.g l = d.g i)) (d.v p) (d.w p (d.g i)) H i
    (by simp)

/-- The polynomial join is used only in the correctness proof. The
specialized call uses the embedded inherited data and the new jet data. -/
theorem joinAt [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] :
    atPoint K H i (join r.active (fun x z => C (t x z))
      (deform r d R (motionData m d) (slideData m d R) M)
      (deform r d R (motionData m d) (slideData m d R) N)) =
    join r.active (fun x z => algebraMap K (Jet K H) (t x z))
      (matrixAt m r d R H i M) (matrixAt m r d R H i N) := by
  rw [map_join]
  simp only [specialize_matrix, constantAt]

/-- Inside the node, the active block of the inherited matrix can be
discarded altogether, before computing any multiplications. -/
theorem localAt (r : Route W I P F (v+1) h S J) (d : Data K P F (v+1) h)
    (i : Fin (v+1)) :
    localM r (dataAt m d R H i) R i (matrixAt m r d R H i M) =
      localM r (dataAt m d R H i) R i (fun a => (M a).map (algebraMap K (Jet K H))) := by
  funext a
  apply Matrix.ext
  intro x y
  cases x <;> cases y <;> rfl

end
end Sudoku.Frontier.Offset.Hermite

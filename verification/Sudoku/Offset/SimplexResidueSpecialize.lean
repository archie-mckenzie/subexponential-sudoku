import Sudoku.Offset.SimplexResidueMotion
import Sudoku.Offset.SimplexCallChange
import Sudoku.Offset.SimplexCallLocal

/-! Specialize the small scalar motions before forming the packet kernels.
The inherited entries lift as constants. A row lookup can always use
the base assignment away from the row's own site. -/
namespace Sudoku.Frontier.SimplexResidue
open SimplexCall SimplexJets SimplexModulus SimplexSize Polynomial
open scoped Classical
noncomputable section

variable {W : Pool} {K I A B P F : Type} [CommRing K]
  {k b v h S J : ℕ} (φ : ZMod (modulus (u k) b) →+* K)
  (r : Route W I P F v h S J) (d : Data K P F v h) (R H : ℕ) (i : Fin v)
  (t : ∀ x, W.OptionAt x → K) (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
  (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K)

theorem constantAt (H : ℕ) (i : Fin v) (x : K) :
    atPoint K H i (C x) = algebraMap K (Jet K H) x := jet_C H _ x

/-- Apply the node to the motion and translation, leaving all the large
matrix operations to the truncated coefficient ring. -/
def dataAt : Data (Jet K H) P F v h where
  U := d.U.map (algebraMap K (Jet K H))
  g := d.g
  a := fun j => atPoint K H i (motion φ d j)
  v := fun p j => algebraMap K (Jet K H) (d.v p j)
  w := fun p j => atPoint K H i (slide φ d R p j)

theorem specialize_data :
    (d.lift (motion φ d) (slide φ d R)).change (atPoint K H i) = dataAt φ d R H i := by
  have U : (d.U.map C).map (atPoint K H i) = d.U.map (algebraMap K (Jet K H)) := by
    ext p q
    exact constantAt H i _
  have mask : (fun p => atPoint K H i ∘ C ∘ d.v p) =
      (fun p j => algebraMap K (Jet K H) (d.v p j)) := by
    exact funext fun p => funext fun j => constantAt H i _
  simp only [Data.lift, Data.change, dataAt, U, mask]
  rfl

theorem specialize_kernel (S J : ℕ) :
    ((d.lift (motion φ d) (slide φ d R)).mat S J R).map (atPoint K H i) =
      (dataAt φ d R H i).mat S J R := by
  rw [Data.map_mat, specialize_data]

def matrixAt (a : Pick W) :=
  SimplexCall.update ((M a).map (algebraMap K (Jet K H)))
    (((dataAt φ d R H i).mat S J R).submatrix (r.addr a) r.col)

theorem specialize_matrix (a : Pick W) :
    (deform r d R (motion φ d) (slide φ d R) M a).map (atPoint K H i) =
      matrixAt φ r d R H i M a := by
  apply Matrix.ext
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e := specialize_kernel φ d R H i S J
      exact congrFun (congrFun e (r.addr a x)) (r.col y)
    | inr y => exact constantAt H i _
  | inr x => cases y <;> exact constantAt H i _

theorem matrixAt_fit {r : Route W I P F v h S J}
    {M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K} (hm : Fits r d R M) :
    Fits r (dataAt φ d R H i) R (matrixAt φ r d R H i M) := by
  have h := (hm.deform (motion φ d) (slide φ d R)).change (atPoint K H i)
  simp only [specialize_data,specialize_matrix] at h
  exact h

theorem dataAt_first (hv : v ≤ u k) :
    eps K H ∣ (dataAt φ d R H i).a i := motion_first φ d hv H i

theorem dataAt_flat (hv : v ≤ u k) (hr : 0 < R) (p : P) :
    eps K H ^ R ∣ (dataAt φ d R H i).v p i - (dataAt φ d R H i).w p (d.g i) := by
  have h := slide_flat φ d hv hr H i p
  rw [constantAt] at h
  exact h

/-- The polynomial join is used only in the correctness proof. The
specialized call uses the embedded inherited data and the new jet data. -/
theorem joinAt [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] :
    atPoint K H i (join r.active (fun x z => C (t x z))
      (deform r d R (motion φ d) (slide φ d R) M)
      (deform r d R (motion φ d) (slide φ d R) N)) =
    join r.active (fun x z => algebraMap K (Jet K H) (t x z))
      (matrixAt φ r d R H i M) (matrixAt φ r d R H i N) := by
  rw [map_join]
  simp only [specialize_matrix, constantAt]

/-- Inside the node, the active block of the inherited matrix can be
discarded altogether, before computing any multiplications. -/
theorem localAt (r : Route W I P F (v+1) h S J) (d : Data K P F (v+1) h)
    (i : Fin (v+1)) :
    localM r (dataAt φ d R H i) R i (matrixAt φ r d R H i M) =
      localM r (dataAt φ d R H i) R i (fun a => (M a).map (algebraMap K (Jet K H))) := by
  funext a
  apply Matrix.ext
  intro x y
  cases x <;> cases y <;> rfl

variable {Y : Type} {site : I → W.X} {L : Pick W → Matrix (I ⊕ A) Y K}

omit [CommRing K] in
theorem siteAt (hr : Reads site L) (a : Pick W) (x : I) :
    L a (.inl x) = L (Function.update W.base (site x) (a (site x))) (.inl x) :=
  hr.row _ _ x (Function.update_self ..).symm

omit [CommRing K] in
theorem fixedAt (hr : Reads site L) (a : Pick W) (x : A) :
    L a (.inr x) = L W.base (.inr x) := hr.extra _ _ x

end
end Sudoku.Frontier.SimplexResidue

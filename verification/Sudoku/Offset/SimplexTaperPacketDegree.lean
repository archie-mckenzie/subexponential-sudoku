import Sudoku.Offset.SimplexTaperPacketBasis
import Sudoku.Offset.SimplexTaperShellDegree

/-! Degrees of the actual packet matrix, including constant merging across
packets. Request rows and target columns may be selected with repetitions. -/
namespace Sudoku.Frontier.SimplexTaperPacketDegree
open Matrix Finset Polynomial Kronecker
open SimplexTaperPacket SimplexTaperDegree SimplexTaperPacketBasis
open SimplexTaperShellPoly (Key)
open SimplexTaperShellDegree (factor fit_factor liftShift conjugate_bound)
open SparseWalshPacketGap (packetCap)
noncomputable section

variable {K P F L : Type} [CommRing K] {u h S J H : ℕ}
local notation "B" => Slot u h S J
local notation "M" => Matrix B B K[X]

theorem factor_eq (S J : ℕ) (i : Fin u) (k : Fin h) (p : K[X]) :
    gaugeBit S J i k p = factor S J p (bit K i) k := by
  apply Matrix.ext
  intro x y
  simp [gaugeBit, SimplexTaperShellDegree.factor, shear, kroneckerMap_apply, bit, SimplexTaperShellPoly.mult,
    apply_ite C, smul_eq_mul]

theorem shift_eq (u S J : ℕ) (w : Fin h → K[X]) :
    shiftBits u S J w = liftShift (Word u) S J w := by
  apply Matrix.ext
  intro x y
  simp [shiftBits, liftShift, kroneckerMap_apply, Matrix.one_apply, ite_mul]

theorem gauge_fit (S J : ℕ) (g : Fin u → Fin h)
    (p : Fin u → K[X]) (hp : ∀ i, (p i).natDegree ≤ H) :
    Fits (fun x => H * SimplexTaperShellLaws.degree x.2) 0 (gauge S J g p) := by
  unfold SimplexTaperPacket.gauge prodBits
  refine Fits.prod _ fun F hf => ?_
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  rw [factor_eq]
  exact fit_factor _ (hp i) _ _

def moving (S J : ℕ) (g : Fin u → Fin h) (p : Fin u → K[X]) (w : Fin h → K[X]) :=
  gauge S J g p * shiftBits u S J w * gauge S J g (-p)

theorem moving_bound (g : Fin u → Fin h)
    (p : Fin u → K[X]) (w : Fin h → K[X])
    (hp : ∀ i, (p i).natDegree ≤ H) (hw : ∀ i, (w i).natDegree ≤ H) (x y : B) :
    (moving S J g p w x y).natDegree ≤ H * (3*J) := by
  rw [moving, shift_eq]
  exact conjugate_bound w hw _ _ (gauge_fit S J g p hp)
    (gauge_fit S J g (-p) (by simpa using hp)) x y

def packetEq (P : Type) (u h S J : ℕ) :
    (P × Slot u h S J) ≃ ((P × Key h S J) × Word u) where
  toFun x := ((x.1,x.2.2),x.2.1)
  invFun x := (x.1.1,x.2,x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def price (P : Type) [Fintype P] (u h S J n : ℕ) :=
  ⌊packetCap (P × Key h S J) (fun _ : Fin u => 1) n⌋₊

variable [Fintype P] [Fintype L]

theorem graded_term (A : Matrix (P × B) (P × B) K[X])
    (hA : Fits (fun i => grade i.2) 0 A)
    (p q : L → P × B) (hp : Function.Injective p) (hq : Function.Injective q) :
    (∏ j, A (p j) (q j)).natDegree ≤ price P u h S J (Fintype.card L) := by
  let e := packetEq P u h S J
  let A' := A.submatrix e.symm e.symm
  have hh : Fits (fun x => SparseWalshGap.weight (fun _ : Fin u => 1) x.2) 0 A' :=
    fun i j hij => hA (e.symm i) (e.symm j) hij
  exact packet_term A' _ hh (e ∘ p) (e ∘ q) (e.injective.comp hp) (e.injective.comp hq)

theorem graded_minor [DecidableEq L] (A : Matrix (P × B) (P × B) K[X])
    (hA : Fits (fun i => grade i.2) 0 A) (U : Matrix L (P × B) K)
    (q : L → P × B) (hq : Function.Injective q) :
    (Matrix.of fun x y => (U.map C * A) x (q y)).det.natDegree ≤
      price P u h S J (Fintype.card L) := by
  apply le_trans _ (Nat.add_zero _).le
  exact product_bound (U.map C) (Matrix.of fun a y => A a (q y))
    (by
      intro p _
      rw [det_apply]
      refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
      simp only [Matrix.of_apply, Matrix.map_apply, ← map_prod]
      exact (natDegree_C _).le)
    (fun p hp => graded_term A hA p q hp hq)

variable [DecidableEq P]

def bases (h S J : ℕ) (a : Fin u → K[X]) (v : P → Fin u → K[X]) :
    Matrix (P × Slot u h S J) (P × Slot u h S J) K[X] :=
  Matrix.of fun x y => if x.1 = y.1 then upper h S J a (v x.1) x.2 y.2 else 0

omit [Fintype P] in
theorem bases_fit (h S J : ℕ) (a : Fin u → K[X]) (v : P → Fin u → K[X])
    (ha : ∀ t i, (a i * v t i).natDegree ≤ 1) :
    Fits (fun i => grade i.2) 0 (bases h S J a v) := by
  intro x y nz
  simp only [bases,Matrix.of_apply] at nz ⊢
  split
  next e =>
    simp only [← e, ↓reduceIte] at nz
    exact upper_fit h S J a (v x.1) (ha x.1) x.2 y.2 nz
  next e => simp [e] at nz

def start (K : Type) [CommRing K] (r : L → P × B) : Matrix L (P × B) K :=
  Matrix.of fun x y => if (r x).1 = y.1 then change u h S J 1 (r x).2 y.2 else 0

def finish (g : Fin u → Fin h) (p : Fin u → K[X]) (w : P → Fin h → K[X])
    (U : Matrix P F K) (q : L → F × B) : Matrix (P × B) L K[X] :=
  Matrix.of fun x y => C (U x.1 (q y).1) *
    (change u h S J (-1 : K[X]) * moving S J g p (w x.1)) x.2 (q y).2

omit [Fintype L] in
theorem start_eq (r : L → P × B) (a : Fin u → K[X]) (v : P → Fin u → K[X])
    (x : L) (y : P × B) :
    ((start K r).map C * bases h S J a v) x y =
      if (r x).1 = y.1 then
        (change u h S J (1 : K[X]) * upper h S J a (v (r x).1)) (r x).2 y.2 else 0 := by
  have e : change u h S J (1 : K[X]) = (change u h S J (1 : K)).map C := by
    simpa using change_const u h S J (1 : K)
  rw [e]
  simp [Matrix.mul_apply, start, bases, Fintype.sum_prod_type, apply_ite C, ite_mul,
    mul_ite, sum_ite_irrel]
  split <;> simp_all

omit [Fintype L] [Fintype P] [DecidableEq P] in
theorem finish_bound (g : Fin u → Fin h) (p : Fin u → K[X]) (w : P → Fin h → K[X])
    (U : Matrix P F K) (q : L → F × B)
    (hp : ∀ i, (p i).natDegree ≤ H) (hw : ∀ t i, (w t i).natDegree ≤ H)
    (x : P × B) (y : L) : (finish g p w U q x y).natDegree ≤ H * (3*J) := by
  have e : change u h S J (-1 : K[X]) = (change u h S J (-1 : K)).map C := by
    simpa using change_const u h S J (-1 : K)
  simp only [finish,Matrix.of_apply, e, Matrix.mul_apply, Matrix.map_apply]
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
  exact (natDegree_C_mul_le _ _).trans (moving_bound g p _ hp (hw x.1) _ _)

omit [Fintype L] in
theorem factorization
    (g : Fin u → Fin h) (a p : Fin u → K[X]) (v : P → Fin u → K[X])
    (w : P → Fin h → K[X]) (U : Matrix P F K) (r : L → P × B) (q : L → F × B) :
    (merge (U.map C) (fun t => kernel S J g a p (v t) (w t))).submatrix r q =
      (start K r).map C * bases h S J a v * finish g p w U q := by
  apply Matrix.ext
  intro x y
  let A := change u h S J (1 : K[X]) * upper h S J a (v (r x).1)
  let Z := change u h S J (-1 : K[X]) * moving S J g p (w (r x).1)
  have eq : kernel S J g a p (v (r x).1) (w (r x).1) = A * Z := by
    unfold kernel A Z moving
    rw [base_eq]
    simp only [mul_assoc]
  rw [Matrix.submatrix_apply,merge,Matrix.of_apply,Matrix.map_apply,eq]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [start_eq, ite_mul, zero_mul, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [DecidableEq P] in
/-- Arbitrary row and column maps are permitted, so collisions of the
original requests need no separate injectivity assumption. -/
theorem minor [DecidableEq L]
    (g : Fin u → Fin h) (a p : Fin u → K[X]) (v : P → Fin u → K[X])
    (w : P → Fin h → K[X]) (U : Matrix P F K)
    (ha : ∀ t i, (a i * v t i).natDegree ≤ 1)
    (hp : ∀ i, (p i).natDegree ≤ H) (hw : ∀ t i, (w t i).natDegree ≤ H)
    (r : L → P × B) (q : L → F × B) :
    ((merge (U.map C) (fun t => kernel S J g a p (v t) (w t))).submatrix r q).det.natDegree ≤
      Fintype.card L * (H * (3*J)) + price P u h S J (Fintype.card L) := by
  classical
  rw [factorization]
  refine product_bound _ _ (fun t ht => graded_minor _ (bases_fit h S J a v ha) (start K r) t ht) ?_
  intro t _
  refine (natDegree_prod_le _ _).trans ?_
  have step := sum_le_sum (s := univ) (fun y _ => finish_bound g p w U q hp hw (t y) y)
  rw [sum_const,card_univ,smul_eq_mul] at step
  exact step

end
end Sudoku.Frontier.SimplexTaperPacketDegree

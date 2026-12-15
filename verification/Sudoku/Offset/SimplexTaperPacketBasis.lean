import Sudoku.Offset.SimplexTaperPacket
import Sudoku.Offset.SimplexTaperDegree

/-! A tensor basis in which every bit shear of a packet raises Hamming
weight. Both basis changes are constant in the interpolation variable. -/
namespace Sudoku.Frontier.SimplexTaperPacketBasis
open Finset Function Kronecker Matrix Polynomial
open SimplexTaperPacket SimplexTaperDegree
open SimplexTaperShellPoly (Key)
noncomputable section

variable {K : Type} [CommRing K] {u h S J : ℕ}
local notation "B" => Slot u h S J

def cell (z : K) (x y : Bool) : K :=
  if x = y then 1 else if x = false then z else 0

def basis (u : ℕ) (z : K) : Matrix (Word u) (Word u) K :=
  Matrix.of fun x y => ∏ i, cell z (x i) (y i)

theorem inverse (u : ℕ) (z : K) :
    basis u z * basis u (-z) = 1 := by
  ext x y
  let f (i : Fin u) (b : Bool) := cell z (x i) b * cell (-z) b (y i)
  have pair (i : Fin u) : ∑ b, f i b = if x i = y i then (1 : K) else 0 := by
    rw [Fintype.sum_bool]
    cases ex : x i <;> cases ey : y i <;> simp [f, cell, ex, ey]
  calc
    _ = ∏ i, ∑ b, f i b := by
      rw [Fintype.prod_sum f]
      simp only [basis, Matrix.mul_apply, Matrix.of_apply, f, prod_mul_distrib]
    _ = _ := by
      simp_rw [pair]
      simp [prod_boole, Matrix.one_apply, funext_iff]

def up (K : Type) [CommRing K] (i : Fin u) : Matrix (Word u) (Word u) K :=
  Matrix.of fun x y => if y i = false then (if update y i true = x then 1 else 0) else 0

theorem move (K : Type) [CommRing K] (i : Fin u) :
    bit K i * basis u 1 = basis u 1 * up K i := by
  ext x y
  rw [bit_mul, Matrix.mul_apply]
  let rest := ∏ j ∈ univ.erase i, cell (1 : K) (x j) (y j)
  have row (b : Bool) :
      basis u (1 : K) (update x i b) y = rest * cell 1 b (y i) := by
    rw [basis, Matrix.of_apply, ← prod_erase_mul _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  have col : basis u (1 : K) x (update y i true) = rest * cell 1 (x i) true := by
    rw [basis, Matrix.of_apply, ← prod_erase_mul _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [row,row]
  cases hx : x i <;> cases hy : y i <;> simp [up, hy, col, cell, hx]

def change (u h S J : ℕ) (z : K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  basis u z ⊗ₖ (1 : Matrix (Key h S J) (Key h S J) K)

def raised (h S J : ℕ) (i : Fin u) (z : K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  1 + z • (up K i ⊗ₖ (1 : Matrix (Key h S J) (Key h S J) K))

theorem undo (u h S J : ℕ) (z : K) :
    change u h S J z * change u h S J (-z) = 1 := by
  rw [change, change, ← mul_kronecker_mul, inverse, one_mul, one_kronecker_one]

theorem conjugate (h S J : ℕ) (i : Fin u) (z : K) :
    baseBit h S J i z * change u h S J 1 =
    change u h S J 1 * raised h S J i z := by
  rw [baseBit, raised, change, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, move]

theorem intertwine {Z A : Type} [Monoid A] (f g : Z → A) (Q₀ : A)
    (h : ∀ i, f i * Q₀ = Q₀ * g i) (l : List Z) :
    (l.map f).prod * Q₀ = Q₀ * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
    rw [← mul_assoc, h, mul_assoc]

def upper (h S J : ℕ) (a v : Fin u → K) :=
  prodBits (fun i => raised h S J i (a i * v i))

theorem base_eq (h S J : ℕ) (a v : Fin u → K) :
    base h S J a v = change u h S J 1 * upper h S J a v * change u h S J (-1) := by
  have ho := intertwine (fun i => baseBit h S J i (a i * v i))
    (fun i => raised h S J i (a i * v i)) (change u h S J 1)
    (fun i => conjugate _ _ _ _ _) (List.ofFn (id : Fin u → Fin u))
  simp only [List.map_ofFn, Function.comp_id] at ho
  unfold base upper prodBits
  rw [← ho, mul_assoc, undo, mul_one]

def grade (x : B) : ℕ := SparseWalshGap.weight (fun _ => 1) x.1

theorem upper_fit (h S J : ℕ) (a v : Fin u → K[X])
    (ha : ∀ i, (a i * v i).natDegree ≤ 1) :
    Fits grade 0 (upper h S J a v) := by
  unfold upper prodBits
  refine Fits.prod _ fun F hf => ?_
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  let G : Matrix (Slot u h S J) (Slot u h S J) K :=
    up K i ⊗ₖ (1 : Matrix (Key h S J) (Key h S J) K)
  have eq : raised h S J i (a i * v i) = shear (a i * v i) G := by
    ext x y
    simp [raised, shear, G, kroneckerMap_apply, up, Matrix.one_apply,
      apply_ite C, smul_eq_mul]
  rw [eq]
  refine fits_shear _ _ _ fun x y he => ?_
  have hu : up K i x.1 y.1 ≠ 0 := left_ne_zero_of_mul he
  have hy : y.1 i = false := by
    by_contra hn
    simp [up, hn] at hu
  have ex : update y.1 i true = x.1 := by
    by_contra hn
    simp [up, hn] at hu
  have hx : x.1 i = true := by rw [← ex,update_self]
  have eqr : (∑ k ∈ univ.erase i, if x.1 k then 1 else 0) =
      ∑ k ∈ univ.erase i, if y.1 k then 1 else 0 := by
    exact sum_congr rfl fun k hk =>
      by rw [← ex, update_of_ne (mem_erase.mp hk).1]
  dsimp only [grade, SparseWalshGap.weight]
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => if x.1 j then 1 else 0) (mem_univ i)]
  simp [hx,hy,eqr,ha i]

theorem change_const (u h S J : ℕ) (z : K) :
    change u h S J (C z) = (change u h S J z).map C := by
  ext x y
  simp [change, kroneckerMap_apply, basis, cell, Matrix.one_apply, apply_ite C]

end
end Sudoku.Frontier.SimplexTaperPacketBasis

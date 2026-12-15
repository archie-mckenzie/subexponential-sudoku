import Sudoku.Offset.SimplexTaperPacket
import Sudoku.Offset.SimplexTaperShellDegree
import Sudoku.Offset.SimplexOffset

/-! The packet merger at the initial interpolation point. The coefficients
of the individual word factors are independent of the monomial. The
rectangular tag map contributes exactly the offset marker. -/
namespace Sudoku.Frontier.SimplexTaperPacketOrigin

open SimplexTaperPacket Finset Function
open SimplexTaperShellPoly (Key)
open scoped Kronecker
noncomputable section

variable {u h S J : ℕ} {K : Type} [CommRing K]
local notation "B" => Slot u h S J
local notation "Aux" => Key h S J

private theorem action (i : Fin u) (t : K) (A : Matrix B B K)
    (x : Word u) (a : Aux) (y : B) :
    (baseBit h S J i t * A) (x,a) y =
      A (x,a) y + t * (A (update x i false,a) y - A (update x i true,a) y) := by
  rw [baseBit, add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, bit, Matrix.one_apply, sub_mul,
    ite_mul, sum_sub_distrib]

def mask (K : Type) [CommRing K] (W : Word u) : Fin u → K :=
  fun i => if W i then 1 else 0

private def factor (φ : ℚ →+* K) (l : List (Fin u)) (W x y : Word u) (i : Fin u) : K :=
  if i ∈ l then φ (SimplexOffsetBits.shear (W i) (x i) (y i))
  else if x i = y i then 1 else 0

private theorem partial_base (φ : ℚ →+* K) (l : List (Fin u)) (hl : l.Nodup)
    (W x y : Word u) (a b : Aux) :
    (l.map (fun i => baseBit h S J i (mask K W i))).prod (x,a) (y,b) =
      (∏ i, factor φ l W x y i) * (if a = b then 1 else 0) := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases e : x = y
    · subst y
      simp [factor]
    have hxy : ∃ i, x i ≠ y i := not_forall.mp (mt funext e)
    obtain ⟨i,hi⟩ := hxy
    rw [prod_eq_zero (mem_univ i) (by simp [factor,hi])]
    simp [e]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, action, ih hl, ih hl, ih hl]
    let z := ∏ k ∈ univ.erase i, factor φ l W x y k
    have up (c : Bool) :
        (∏ k, factor φ l W (update x i c) y k) =
          (if c = y i then 1 else 0) * z := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [factor,hi]
      · refine prod_congr rfl fun k hk => ?_
        simp [factor, update_of_ne (mem_erase.mp hk).1]
    have st : (∏ k, factor φ (i::l) W x y k) =
        φ (SimplexOffsetBits.shear (W i) (x i) (y i)) * z := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [factor]
      · refine prod_congr rfl fun k hk => ?_
        simp [factor, (mem_erase.mp hk).1]
    have base0 : (∏ k, factor φ l W x y k) = (if x i = y i then 1 else 0) * z := by
      simpa only [update_eq_self] using up (x i)
    rw [up, up, st, base0]
    cases hx : x i <;> cases hy : y i <;> cases hw : W i <;>
      simp [SimplexOffsetBits.shear, SimplexOffsetBits.N, mask, hw] <;>
      split <;> ring

theorem base_origin (φ : ℚ →+* K) (W x y : Word u) (a b : Aux) :
    base h S J 1 (mask K W) (x,a) (y,b) =
      if a = b then φ (SimplexOffsetBits.bitKernel x W y) else 0 := by
  have hh : (List.ofFn (id : Fin u → Fin u)).Nodup :=
    List.nodup_ofFn_ofInjective Function.injective_id
  have h0 := partial_base φ _ hh W x y a b
  simp only [← List.ofFn_comp', factor, List.mem_ofFn, exists_eq, id_eq,
    ↓reduceIte] at h0
  simp [base, prodBits, h0, SimplexOffsetBits.bitKernel]

theorem gauge_zero (S J : ℕ) (g : Fin u → Fin h) : gauge S J g (0 : Fin u → K) = 1 := by
  simp [SimplexTaperPacket.gauge, prodBits, gaugeBit]

theorem origin (φ : ℚ →+* K) (g : Fin u → Fin h) (W : Word u) (x y : B) :
    kernel S J g 1 0 (mask K W) 0 x y =
      φ (if y.2 = x.2 then SimplexOffsetBits.bitKernel x.1 W y.1 else 0) := by
  rw [kernel, neg_zero, gauge_zero, shiftBits, SimplexTaperShellDegree.zero_shift,
    Matrix.one_kronecker_one, mul_one, mul_one, mul_one]
  simpa [eq_comm,apply_ite] using base_origin φ W x.1 y.1 x.2 y.2

open Polynomial
variable {I T R P Q : Type} {k : ℕ}
  (d : SimplexOffset.Buckets T R (Slot u h S J) P Q k)
  (owner : R → Word u) (W : P → Word u) (g : Fin u → Fin h)

def source (r : R) : P × B := (d.packet r,owner r,(d.coord (d.tgt r)).2)
def dest (t : T) : Q × B := (d.tag t,d.coord t)
def merged : Matrix (P × B) (Q × B) ℚ[X] :=
  merge d.payload (fun p => kernel S J g 1 0 (mask ℚ[X] (W p)) 0)

theorem merge_apply (r : R) (t : T) :
    X ^ d.rowDegree r * merged d W g (source d owner r) (dest d t) =
      d.entry (d.kernel owner W) r t := by
  change X ^ _ * (d.payload (d.packet r) (d.tag t) *
    kernel S J g 1 0 (mask ℚ[X] (W (d.packet r))) 0
      (owner r,(d.coord (d.tgt r)).2) (d.coord t)) = _
  rw [origin C]
  simp only [SimplexOffset.Buckets.entry, SimplexOffset.Buckets.payload, Matrix.of_apply,
    SimplexOffset.Buckets.kernel]
  split
  · rw [← mul_assoc, ← pow_add, mul_comm, C_mul_X_pow_eq_monomial]
    by_cases h' : (d.coord t).2 = (d.coord (d.tgt r)).2 <;> simp [h']
  · rw [zero_mul, mul_zero]

theorem selection (pick : I → R) (f : I → T) :
    Matrix.of (fun i j => X ^ d.rowDegree (pick i) *
      merged d W g (source d owner (pick i)) (dest d (f j))) =
      d.matrix owner W pick f := by
  ext i j : 1
  exact merge_apply d owner W g _ _

open scoped Classical

theorem extract [Fintype I] (align : ∀ r, W (d.packet r) =
    SimplexOffsetBits.xor (owner r) (d.coord (d.tgt r)).1)
    (pick : I → R) (f : I ↪ T) (v : I → I) (valid : ∀ i, d.tgt (pick i) = f (v i)) :
    ((SimplexOffsetRecovery.marked (d.hamming ∘ f) v
      (Matrix.of (fun i j => X ^ d.rowDegree (pick i) *
        merged d W g (source d owner (pick i)) (dest d (f j))))).coeff
      (∑ i, d.hamming (f i))).coeff (2 * ∑ i, d.targetDegree (f i)) =
      if Function.Injective v then 1 else 0 := by
  rw [selection]
  exact d.recover_term owner W align pick f v valid

end
end Sudoku.Frontier.SimplexTaperPacketOrigin

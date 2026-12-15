import Sudoku.Offset.SimplexCall
import Sudoku.Offset.SimplexOffsetNative
import Sudoku.Offset.SimplexTaperPacketOrigin
import Sudoku.Offset.SimplexTaperPacketMap

/-! The native request table at zero is a row scaling of a submatrix of
the rectangular merger. In a pair of equal determinants all row scalings
become the product of local two-marker weights. -/

namespace Sudoku.Frontier.SimplexTaperPacketNative
open Finset Polynomial SimplexOffsetPacking SimplexTaperPacket SimplexTaperPacketOrigin
open SimplexTaperShellPoly (Key)
open SimplexOffset (Routing)
open scoped Classical
noncomputable section

variable {T : Type} {u h S J k B H : ℕ}
    (d : Routing T (Key h S J) u k B H) (g : Fin u → Fin h)

abbrev Coeff := ℚ[X][X]

def data : SimplexCall.Data Coeff (Packet (Word u) k H) (Fin k × Fin B) u h where
  U := d.layout.payload.map (C : ℚ[X] →+* Coeff)
  g := g
  a := 1
  v := fun p => mask Coeff p.1
  w := fun _ => 0

theorem initial (R : ℕ) :
    (data d g).mat S J R =
      (merged d.layout Prod.fst g).map (C : ℚ[X] →+* Coeff) := by
  unfold SimplexCall.Data.mat data merged
  rw [map_merge]
  congr 1
  funext p
  rw [map_kernel]
  congr 1
  all_goals ext i; simp [mask,apply_ite]

def input (v : T → T) (hv : d.supported v) : T → Packet (Word u) k H × Slot u h S J :=
  source d.layout d.input ∘ d.pick v hv

def column : T → (Fin k × Fin B) × Slot u h S J := dest d.layout ∘ d.f

def matrix (v : T → T) (hv : d.supported v) :=
  (merged d.layout Prod.fst g).submatrix (input d v hv) (column d)

def rawMatrix (R : ℕ) (v : T → T) (hv : d.supported v) :=
  ((data d g).mat S J R).submatrix (input d v hv) (column d)

def marker (v : T → T) (hv : d.supported v) (i : T) : Coeff :=
  X ^ d.primary (v i) * C (X ^ (2*d.layout.rowDegree (d.pick v hv i)))

theorem raw (R : ℕ) (v : T → T) (hv : d.supported v) :
    rawMatrix d g R v hv = (matrix d g v hv).map (C : ℚ[X] →+* Coeff) := by
  rw [rawMatrix, initial]
  rfl

theorem input_owner (v : T → T) (hv : d.supported v) (i : T) :
    (input d v hv i).2.1 = d.owner i := rfl

theorem column_injective : Function.Injective (column d) := by
  intro i j eq
  exact d.f.injective (d.layout.col_inj _ _ (congrArg Prod.snd eq) (congrArg Prod.fst eq))

theorem root (v : T → T) (hv : d.supported v) :
    d.root v = Matrix.of (fun i j =>
      X ^ d.layout.rowDegree (d.pick v hv i) * matrix d g v hv i j) := by
  rw [SimplexOffset.Routing.root, dite_eq_left hv]
  exact (selection d.layout d.input Prod.fst g (d.pick v hv) d.f).symm

variable [Fintype T] [DecidableEq T]

theorem marked_eq (R : ℕ) (v : T → T) (hv : d.supported v) :
    SimplexOffsetRecovery.marked d.primary v (d.root v) =
      (∏ i, marker d v hv i) * (rawMatrix d g R v hv).det ^ 2 := by
  rw [SimplexOffsetRecovery.marked, root d g v hv, Matrix.det_mul_column,
    mul_pow, ← C_mul_X_pow_eq_monomial, map_mul, raw]
  change C _ * C _ * (X : Coeff) ^ _ =
    _ * ((C : ℚ[X] →+* Coeff).mapMatrix (matrix d g v hv)).det ^ 2
  rw [← RingHom.map_det, ← map_pow]
  simp only [marker, Finset.prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, ← pow_mul,
    SimplexTaperRecovery.mass, ← Finset.mul_sum]
  rw [Nat.mul_comm 2]
  ring

theorem marked_eq_reindex (R : ℕ) (v : T → T) (hv : d.supported v) (e : T ≃ T) :
    SimplexOffsetRecovery.marked d.primary v (d.root v) =
      (∏ i, marker d v hv i) * ((rawMatrix d g R v hv).submatrix id e).det ^ 2 := by
  rw [marked_eq d g R v hv, Matrix.det_permute', mul_pow]
  have one : (((Equiv.Perm.sign e : ℤ) : Coeff))^2 = 1 := by
    rw [sq,← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
    simp
  rw [one,one_mul]

end
end Sudoku.Frontier.SimplexTaperPacketNative

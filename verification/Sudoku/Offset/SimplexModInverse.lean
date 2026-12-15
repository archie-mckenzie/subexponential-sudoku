import Sudoku.Offset.SimplexModReduce
import Sudoku.Offset.SimplexModulus

/-! Explicit residues of all reciprocals at natural interpolation nodes.
For d between one and u even the composite modulus admits this quotient. -/
namespace Sudoku.Frontier.SimplexModInverse

open SimplexModulus SimplexModReduce
noncomputable section

variable (u b : ℕ)
local notation "D" => domain (modulus u b)
local notation "Z" => ZMod (modulus u b)

def invNat (d : ℕ) : Z := -((((modulus u b - 1) / d : ℕ) : Z))

def invDiff (a c : ℕ) : Z := invNat u b (a - c) - invNat u b (c - a)

theorem invNat_rep {d : ℕ} (hd : d ≤ u) : Represents (d : ℚ)⁻¹ (invNat u b d) := by
  by_cases h : d = 0
  · simpa [invNat,h] using Represents.zero (modulus u b)
  have hp : 0 < d := Nat.pos_of_ne_zero h
  have hdiv := Nat.dvd_factorial hp hd
  have hd' : d ∣ modulus u b - 1 := by
    unfold modulus
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left hdiv _
  have hn : 0 < modulus u b := by unfold modulus; positivity
  have he : (modulus u b - 1) / d * d + 1 = modulus u b := by
    rw [Nat.div_mul_cancel hd']
    omega
  refine ⟨1,d,hp,isUnit_of_dvd_unit (Nat.cast_dvd_cast hdiv) (unit u b),
    by rw [inv_mul_cancel₀ (by positivity),Int.cast_one],?_⟩
  have he' := congrArg (fun z : ℕ => (z : Z)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self] at he'
  rw [invNat,neg_mul, Int.cast_one,neg_eq_iff_add_eq_zero]
  exact he'

theorem invDiff_rep {a c : ℕ} (ha : a ≤ u) (hc : c ≤ u) :
    Represents ((a : ℚ) - c)⁻¹ (invDiff u b a c) := by
  have h := (invNat_rep u b (d := a - c) (by omega)).add
    (invNat_rep u b (d := c - a) (by omega)).neg
  have he : ((↑(a-c) : ℚ)⁻¹ + -(↑(c-a) : ℚ)⁻¹) = ((a : ℚ) - c)⁻¹ := by
    rcases le_total c a with h | h
    · simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,inv_zero,zero_add, Nat.cast_sub h,
        ← inv_neg,neg_sub]
  rw [he] at h
  rwa [invDiff,sub_eq_add_neg (invNat _ _ _)]

def scalar (q : ℚ) (z : Z) (h : Represents q z) : D := ⟨q,z,h⟩

theorem reduce_scalar (q : ℚ) (z : Z) (h : Represents q z) :
    reduce _ (scalar u b q z h) = z :=
  (reduced _).unique h

end
end Sudoku.Frontier.SimplexModInverse

import Sudoku.CanonicalWeights
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
import Mathlib.Data.Nat.Size

/-!
# Binary storage for canonical cover weights

The objective can have exponentially large numerical values. Its data
representation must therefore use binary words, not the unary natural fields
used by the SAT input format. This file constructs the weight words directly
and bounds the widths of actual, unnormalized binary additions. It does not
charge a natural-number arithmetic operation as one machine transition.
-/

namespace Sudoku.CanonicalWeightBits

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

theorem toNat_append (xs ys : List Bool) :
    BinaryArithmetic.toNat (xs ++ ys) =
      BinaryArithmetic.toNat xs + 2 ^ xs.length * BinaryArithmetic.toNat ys := by
  induction xs with
  | nil => simp [BinaryArithmetic.toNat]
  | cons bit xs ih =>
    simp only [List.cons_append, BinaryArithmetic.toNat_cons, List.length_cons, ih,
      Nat.pow_succ]
    ring

@[simp] theorem toNat_false_replicate (n : ℕ) :
    BinaryArithmetic.toNat (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem toNat_bits (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit bit n hn ih =>
    rw [Nat.bits_append_bit _ _ hn, BinaryArithmetic.toNat_cons, ih]
    cases bit <;> simp [BinaryArithmetic.bitVal, Nat.bit_val, Nat.add_comm]

/-- Two one-bits at positions `i` and `m`, constructed with `m+1` Boolean
cells and without evaluating the exponentially large objective in unary. -/
def word {m : ℕ} (i : Fin m) : List Bool :=
  List.replicate i.val false ++ [true] ++
    List.replicate (m - i.val - 1) false ++ [true]

theorem word_length {m : ℕ} (i : Fin m) : (word i).length = m + 1 := by
  have hi := i.isLt
  simp only [word, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem word_value {m : ℕ} (i : Fin m) :
    BinaryArithmetic.toNat (word i) = CanonicalWeights.weight i := by
  have hi := i.isLt
  have he : i.val + 1 + (m - i.val - 1) = m := by omega
  simp only [word, toNat_append, toNat_false_replicate, List.length_append,
    List.length_replicate, List.length_singleton, BinaryArithmetic.toNat_cons,
    BinaryArithmetic.toNat_nil, BinaryArithmetic.bitVal_true, mul_zero,
    add_zero, mul_one, zero_add]
  rw [he]
  simp only [CanonicalWeights.weight, Nat.add_comm]

/-- An actual sequence of the upstream binary-addition routines. Trailing
zeros are allowed; their widths are accounted for rather than normalized free. -/
def sumWords {m : ℕ} : List (Fin m) → List Bool
  | [] => []
  | i :: rest => BinaryArithmetic.add (word i) (sumWords rest)

theorem sumWords_value {m : ℕ} (indices : List (Fin m)) :
    BinaryArithmetic.toNat (sumWords indices) =
      (indices.map CanonicalWeights.weight).sum := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp [sumWords, BinaryArithmetic.toNat_add, word_value, ih]

theorem sumWords_length {m : ℕ} (indices : List (Fin m)) :
    (sumWords indices).length ≤ m + indices.length + 1 := by
  induction indices with
  | nil => simp [sumWords]
  | cons i rest ih =>
    have h := BinaryArithmetic.length_add (word i) (sumWords rest)
    rw [word_length] at h
    change (BinaryArithmetic.add (word i) (sumWords rest)).length ≤ _
    simp only [List.length_cons]
    omega

/-- A subfamily never needs more than linearly many binary cells, even
when the additions leave leading zero padding in their results. -/
theorem sumWords_length_of_nodup {m : ℕ} (indices : List (Fin m))
    (h : indices.Nodup) : (sumWords indices).length ≤ 2 * m + 1 := by
  have hc : indices.length ≤ m := by
    simpa only [Fintype.card_fin] using List.Nodup.length_le_card h
  exact (sumWords_length indices).trans (by omega)

/-- The canonical objective has at most `2m+1` significant binary bits.
This also applies to optimum values stored in the subset-table DP. -/
theorem objective_size_le {E : Type*} [DecidableEq E]
    (available selected : Finset E) (hsub : selected ⊆ available) :
    Nat.size (∑ e ∈ selected, CanonicalWeights.weightOn available e) ≤
      2 * available.card + 1 := by
  apply Nat.size_le.mpr
  have h := CanonicalWeights.weightOn_sum_lt_bound available selected hsub
  have hm : available.card + 1 ≤ 2 ^ (available.card + 1) := by
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := available.card + 1))
  apply h.trans_le
  calc
    (available.card + 1) * 2 ^ available.card ≤
        2 ^ (available.card + 1) * 2 ^ available.card :=
      Nat.mul_le_mul_right _ hm
    _ = 2 ^ (2 * available.card + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega

theorem objective_bits_length_le {E : Type*} [DecidableEq E]
    (available selected : Finset E) (hsub : selected ⊆ available) :
    (∑ e ∈ selected, CanonicalWeights.weightOn available e).bits.length ≤
      2 * available.card + 1 := by
  rw [Nat.size_eq_bits_len]
  exact objective_size_le available selected hsub

end Sudoku.CanonicalWeightBits

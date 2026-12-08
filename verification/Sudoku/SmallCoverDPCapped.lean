import Sudoku.SmallCoverDP
import Sudoku.MinPlusCellProgram
import Sudoku.CanonicalWeightBits

/-!
# Capped binary values for the concrete cover dynamic program

Infinity is represented by a finite sentinel. A minimum with the previous
table value automatically clips every addition at that sentinel, so the
actual finite min-plus kernel needs no infinity test. The cap identity below
connects those concrete binary operations to the extended-natural recurrence.
-/

namespace Sudoku.SmallCoverDPCapped

open OAI.Algorithms.SubexponentialSAT
open BinaryArithmetic
open scoped BigOperators

/-- Values above `bound`, including infinity, are represented by `bound`. -/
def cap (bound : ℕ) : ℕ∞ → ℕ := ENat.recTopCoe bound (min bound)

@[simp] theorem cap_top (bound : ℕ) : cap bound ⊤ = bound := rfl

@[simp] theorem cap_natCast (bound n : ℕ) : cap bound (n : ℕ∞) = min bound n := rfl

@[simp] theorem cap_zero (bound : ℕ) : cap bound 0 = 0 := by
  change min bound 0 = 0
  simp

private theorem natCast_min (a b : ℕ) :
    ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  by_cases h : a ≤ b
  · simp [min_eq_left h, min_eq_left (ENat.natCast_le_natCast.mpr h)]
  · have h' := le_of_not_ge h
    simp [min_eq_right h', min_eq_right (ENat.natCast_le_natCast.mpr h')]

theorem natCast_cap (bound : ℕ) (x : ℕ∞) :
    (cap bound x : ℕ∞) = min (bound : ℕ∞) x := by
  refine ENat.recTopCoe ?_ (fun n => ?_) x
  · simp
  · exact natCast_min bound n

private theorem cap_minplus_extended (bound weight : ℕ) (x y : ℕ∞) :
    min (bound : ℕ∞) (min x ((weight : ℕ∞) + y)) =
      min (min (bound : ℕ∞) x) ((weight : ℕ∞) + min (bound : ℕ∞) y) := by
  rw [← min_assoc]
  by_cases hy : y ≤ (bound : ℕ∞)
  · rw [min_eq_right hy]
  · have hby : (bound : ℕ∞) ≤ y := le_of_not_ge hy
    have hsum : (bound : ℕ∞) ≤ (weight : ℕ∞) + y :=
      hby.trans (le_add_of_nonneg_left (show (0 : ℕ∞) ≤ weight from bot_le))
    have hself : (bound : ℕ∞) ≤ (weight : ℕ∞) + (bound : ℕ∞) :=
      le_add_of_nonneg_left (show (0 : ℕ∞) ≤ weight from bot_le)
    rw [min_eq_left hby, min_eq_left ((min_le_left _ _).trans hsum),
      min_eq_left ((min_le_left _ _).trans hself)]

/-- This identity justifies executing the ordinary finite min-plus kernel
on capped table entries, with no arithmetic on an infinity tag. -/
theorem cap_minplus (bound weight : ℕ) (x y : ℕ∞) :
    cap bound (min x ((weight : ℕ∞) + y)) =
      min (cap bound x) (weight + cap bound y) := by
  apply ENat.natCast_inj.mp
  simp only [natCast_min, ENat.natCast_add, natCast_cap]
  exact cap_minplus_extended bound weight x y

/-- Every decision below the sentinel has exactly its original meaning. -/
theorem cap_le_iff (bound budget : ℕ) (hbudget : budget < bound) (x : ℕ∞) :
    cap bound x ≤ budget ↔ x ≤ (budget : ℕ∞) := by
  rw [← ENat.natCast_le_natCast, natCast_cap]
  have hb : ¬ (bound : ℕ∞) ≤ (budget : ℕ∞) := by
    simpa only [ENat.natCast_le_natCast] using (not_le_of_gt hbudget)
  constructor
  · intro h
    exact (min_le_iff.mp h).resolve_left hb
  · intro h
    exact (min_le_right _ _).trans h

variable {E U : Type*} [DecidableEq E] [DecidableEq U]

/-- Binary words computed by successive executions of the finite cell.
This specifies table contents; physical table scans are separate programs. -/
def wordValue (sentinel : List Bool) (edge : E → Finset U)
    (weight : E → List Bool) : List E → Finset U → List Bool
  | [], x => if x = ∅ then [] else sentinel
  | e :: es, x => MinPlusCellProgram.minBits (wordValue sentinel edge weight es x)
      (add (weight e) (wordValue sentinel edge weight es (x \ edge e)))

/-- Exact refinement of the mathematical recurrence by the binary words. -/
theorem wordValue_value (sentinel : List Bool) (edge : E → Finset U)
    (weight : E → List Bool) (available : List E) (x : Finset U) :
    toNat (wordValue sentinel edge weight available x) =
      cap (toNat sentinel)
        (SmallCoverDP.value edge (fun e => toNat (weight e)) available x) := by
  induction available generalizing x with
  | nil =>
    by_cases hx : x = ∅ <;> simp [wordValue, SmallCoverDP.value, hx]
  | cons e es ih =>
    simp only [wordValue, MinPlusCellProgram.toNat_minBits, toNat_add, ih,
      SmallCoverDP.value, cap_minplus]

theorem wordValue_value_of_weights (sentinel : List Bool) (edge : E → Finset U)
    (words : E → List Bool) (weight : E → ℕ) (hweight : ∀ e, toNat (words e) = weight e)
    (available : List E) (x : Finset U) :
    toNat (wordValue sentinel edge words available x) =
      cap (toNat sentinel) (SmallCoverDP.value edge weight available x) := by
  simpa only [hweight] using wordValue_value sentinel edge words available x

/-- Below the sentinel, the finite binary recurrence decides exactly the
existence of a covering sublist within the requested objective budget. -/
theorem wordValue_correct (sentinel : List Bool) (edge : E → Finset U)
    (words : E → List Bool) (weight : E → ℕ) (hweight : ∀ e, toNat (words e) = weight e)
    (available : List E) (x : Finset U) (budget : ℕ)
    (hbudget : budget < toNat sentinel) :
    toNat (wordValue sentinel edge words available x) ≤ budget ↔
      ∃ chosen : List E, chosen.Sublist available ∧ x ⊆ SmallCoverDP.covered edge chosen ∧
        SmallCoverDP.cost weight chosen ≤ budget := by
  rw [wordValue_value_of_weights sentinel edge words weight hweight,
    cap_le_iff _ budget hbudget]
  exact SmallCoverDP.value_le_iff edge weight available x budget

/-- Unnormalized additions increase the stored width by at most one bit
per processed input set. No free normalization step is assumed. -/
theorem wordValue_length_le (sentinel : List Bool) (edge : E → Finset U)
    (weight : E → List Bool) (available : List E) (width : ℕ)
    (hsentinel : sentinel.length ≤ width)
    (hweight : ∀ e ∈ available, (weight e).length ≤ width) (x : Finset U) :
    (wordValue sentinel edge weight available x).length ≤ width + available.length := by
  induction available generalizing x with
  | nil =>
    by_cases hx : x = ∅ <;> simp [wordValue, hx, hsentinel]
  | cons e es ih =>
    have htail : ∀ a ∈ es, (weight a).length ≤ width :=
      fun a ha => hweight a (List.mem_cons_of_mem _ ha)
    have hx := ih htail x
    have hy := ih htail (x \ edge e)
    have hw := hweight e (by simp)
    have ha := length_add (weight e) (wordValue sentinel edge weight es (x \ edge e))
    have hm := MinPlusCellProgram.length_minBits (wordValue sentinel edge weight es x)
      (add (weight e) (wordValue sentinel edge weight es (x \ edge e)))
    simp only [wordValue, List.length_cons]
    omega

/-- A sentinel above all canonical subfamily objectives. It is constructed
directly as bits, without traversing its exponentially large unary value. -/
def sentinelWord (m : ℕ) : List Bool := List.replicate (2 * m + 1) false ++ [true]

@[simp] theorem sentinelWord_length (m : ℕ) : (sentinelWord m).length = 2 * m + 2 := by
  simp [sentinelWord]

theorem sentinelWord_value (m : ℕ) : toNat (sentinelWord m) = 2 ^ (2 * m + 1) := by
  simp [sentinelWord, CanonicalWeightBits.toNat_append]

/-- The same sentinel bounds the fixed global `Fin m` weights throughout
all filtered families and recovery queries; no reindexing is performed. -/
theorem canonical_total_lt_sentinel {m : ℕ} (s : Finset (Fin m)) :
    CanonicalWeights.total s < toNat (sentinelWord m) := by
  rw [sentinelWord_value]
  have hm : m + 1 ≤ 2 ^ (m + 1) :=
    Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1))
  apply (CanonicalWeights.total_lt_bound s).trans_le
  calc
    (m + 1) * 2 ^ m ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hm
    _ = 2 ^ (2 * m + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega

theorem canonical_list_cost_eq_total {m : ℕ} (indices : List (Fin m))
    (h : indices.Nodup) :
    SmallCoverDP.cost CanonicalWeights.weight indices =
      CanonicalWeights.total indices.toFinset := by
  induction indices with
  | nil => simp [SmallCoverDP.cost, CanonicalWeights.total]
  | cons i rest ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
    have hi : i ∉ rest.toFinset := by simpa using hnot
    calc
      SmallCoverDP.cost CanonicalWeights.weight (i :: rest) =
          CanonicalWeights.weight i + SmallCoverDP.cost CanonicalWeights.weight rest := rfl
      _ = CanonicalWeights.weight i + CanonicalWeights.total rest.toFinset := by
        rw [ih htail]
      _ = CanonicalWeights.total (i :: rest).toFinset := by
        simp [CanonicalWeights.total, hi]

theorem canonical_list_cost_lt_sentinel {m : ℕ} (indices : List (Fin m))
    (h : indices.Nodup) :
    SmallCoverDP.cost CanonicalWeights.weight indices < toNat (sentinelWord m) := by
  rw [canonical_list_cost_eq_total indices h]
  exact canonical_total_lt_sentinel indices.toFinset

theorem canonical_cost_lt_sentinel {E : Type*} [DecidableEq E]
    (available selected : Finset E) (hsub : selected ⊆ available) :
    (∑ e ∈ selected, CanonicalWeights.weightOn available e) <
      toNat (sentinelWord available.card) := by
  rw [sentinelWord_value]
  exact Nat.size_le.mp (CanonicalWeightBits.objective_size_le available selected hsub)

theorem canonical_wordValue_length {m : ℕ} (edge : Fin m → Finset U)
    (available : List (Fin m)) (x : Finset U) :
    (wordValue (sentinelWord m) edge CanonicalWeightBits.word available x).length ≤
      2 * m + 2 + available.length := by
  apply wordValue_length_le _ _ _ _ (2 * m + 2)
  · simp
  · intro e _
    rw [CanonicalWeightBits.word_length]
    omega

theorem canonical_wordValue_length_of_nodup {m : ℕ} (edge : Fin m → Finset U)
    (available : List (Fin m)) (h : available.Nodup) (x : Finset U) :
    (wordValue (sentinelWord m) edge CanonicalWeightBits.word available x).length ≤
      3 * m + 2 := by
  have hl : available.length ≤ m := by
    simpa only [Fintype.card_fin] using List.Nodup.length_le_card h
  exact (canonical_wordValue_length edge available x).trans (by omega)

end Sudoku.SmallCoverDPCapped

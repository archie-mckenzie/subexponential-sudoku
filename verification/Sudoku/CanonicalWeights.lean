import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit cardinality-preserving tie-breaking weights

For `m` indexed sets, give index `i` weight `2^m + 2^i`.  The high
part prioritizes cardinality and the low part is an injective binary code.
All the definitions on `Fin m` are computable.  The numbers have `O(m)`
bits; this module proves their order properties, not a machine cost bound.
-/

namespace Sudoku.CanonicalWeights

open scoped BigOperators

variable {m : ℕ}

def binaryCode (s : Finset (Fin m)) : ℕ := ∑ i ∈ s, 2 ^ i.val

def weight (i : Fin m) : ℕ := 2 ^ m + 2 ^ i.val

def total (s : Finset (Fin m)) : ℕ := ∑ i ∈ s, weight i

theorem weight_pos (i : Fin m) : 0 < weight i := by
  unfold weight
  positivity

theorem binaryCode_eq_image (s : Finset (Fin m)) :
    binaryCode s = ∑ i ∈ s.image Fin.val, 2 ^ i := by
  unfold binaryCode
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact Fin.ext hab

theorem binaryCode_lt (s : Finset (Fin m)) : binaryCode s < 2 ^ m := by
  rw [binaryCode_eq_image]
  apply Nat.geomSum_lt (by decide)
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact j.isLt

theorem binaryCode_injective : Function.Injective (@binaryCode m) := by
  intro s t h
  rw [binaryCode_eq_image, binaryCode_eq_image] at h
  have himage := Finset.geomSum_injective (by decide : 2 ≤ 2) h
  exact Finset.image_injective Fin.val_injective himage

theorem total_eq (s : Finset (Fin m)) :
    total s = s.card * 2 ^ m + binaryCode s := by
  simp [total, weight, binaryCode, Finset.sum_add_distrib]

/-- Comparing the weighted objective first compares the number of sets. -/
theorem card_le_of_total_le {s t : Finset (Fin m)} (h : total s ≤ total t) :
    s.card ≤ t.card := by
  rw [total_eq, total_eq] at h
  have ht := binaryCode_lt t
  by_contra hcard
  have hc : t.card + 1 ≤ s.card := by omega
  have hp := Nat.mul_le_mul_right (2 ^ m) hc
  nlinarith

/-- No two distinct subfamilies tie for the weighted objective. -/
theorem total_injective : Function.Injective (@total m) := by
  intro s t h
  have hc : s.card = t.card := Nat.le_antisymm
    (card_le_of_total_le h.le) (card_le_of_total_le h.ge)
  apply binaryCode_injective
  rw [total_eq, total_eq, hc] at h
  omega

/-- The entire objective is bounded by a number with linearly many index
bits, rather than by a double exponential in the number of indices. -/
theorem total_lt_bound (s : Finset (Fin m)) : total s < (m + 1) * 2 ^ m := by
  rw [total_eq]
  have hcode := binaryCode_lt s
  have hc : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
  have hp := Nat.mul_le_mul_right (2 ^ m) hc
  nlinarith

/-- Named weights for an arbitrary finite index type, using its finite
enumeration. For executable indexed inputs use `weight` directly. -/
noncomputable def weightFor (α : Type*) [Fintype α] (a : α) : ℕ :=
  weight (Fintype.equivFin α a)

theorem weightFor_pos (α : Type*) [Fintype α] (a : α) : 0 < weightFor α a :=
  weight_pos _

theorem weightFor_sum_eq (α : Type*) [Fintype α] (s : Finset α) :
    (∑ a ∈ s, weightFor α a) = total (s.image (Fintype.equivFin α)) := by
  classical
  unfold total weightFor
  rw [Finset.sum_image]
  intro a _ b _ h
  exact (Fintype.equivFin α).injective h

theorem weightFor_sum_injective (α : Type*) [Fintype α] :
    Function.Injective (fun s : Finset α => ∑ a ∈ s, weightFor α a) := by
  classical
  intro s t h
  change (∑ a ∈ s, weightFor α a) = (∑ a ∈ t, weightFor α a) at h
  rw [weightFor_sum_eq, weightFor_sum_eq] at h
  exact Finset.image_injective (Fintype.equivFin α).injective (total_injective h)

theorem weightFor_card_le (α : Type*) [Fintype α] (s t : Finset α)
    (h : (∑ a ∈ s, weightFor α a) ≤ (∑ a ∈ t, weightFor α a)) :
    s.card ≤ t.card := by
  classical
  rw [weightFor_sum_eq, weightFor_sum_eq] at h
  have hc := card_le_of_total_le h
  simpa only [Finset.card_image_of_injective _ (Fintype.equivFin α).injective] using hc

/-- Any finite index type admits positive, distinct-subset weights that
prioritize cardinality. The concrete weights above supply this existence
statement; there is no generic-position or perturbation assumption. -/
theorem exists_weights (α : Type*) [Fintype α] :
    ∃ w : α → ℕ,
      (∀ a, 0 < w a) ∧
      Function.Injective (fun s : Finset α => ∑ a ∈ s, w a) ∧
      (∀ s t : Finset α, (∑ a ∈ s, w a) ≤ (∑ a ∈ t, w a) → s.card ≤ t.card) :=
  ⟨weightFor α, weightFor_pos α, weightFor_sum_injective α, weightFor_card_le α⟩

section Available

variable {E : Type*} [DecidableEq E]

/-- Weights enumerate only the explicitly available indices. This avoids
enumerating every possible set in the universe when the indices are sets. -/
noncomputable def weightOn (available : Finset E) (e : E) : ℕ :=
  if h : e ∈ available then weightFor ↥available ⟨e, h⟩ else 0

theorem weightOn_pos (available : Finset E) (e : E) (he : e ∈ available) :
    0 < weightOn available e := by
  simpa [weightOn, he] using weightFor_pos ↥available ⟨e, he⟩

theorem weightOn_sum_eq (available s : Finset E) (hs : s ⊆ available) :
    (∑ e ∈ s, weightOn available e) =
      ∑ e ∈ s.subtype (· ∈ available), weightFor ↥available e := by
  have hmap := Finset.subtype_map_of_mem (fun e he => hs he)
  calc
    _ = ∑ e ∈ (s.subtype (· ∈ available)).map (Function.Embedding.subtype _),
        weightOn available e := by rw [hmap]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro e _
      change weightOn available e.val = weightFor ↥available e
      simp [weightOn, e.property]

/-- Available subfamilies are distinguished by their total weights. -/
theorem weightOn_separates (available s t : Finset E)
    (hs : s ⊆ available) (ht : t ⊆ available)
    (h : (∑ e ∈ s, weightOn available e) = (∑ e ∈ t, weightOn available e)) :
    s = t := by
  rw [weightOn_sum_eq available s hs, weightOn_sum_eq available t ht] at h
  have hsub := weightFor_sum_injective ↥available h
  have hsmap := Finset.subtype_map_of_mem (fun e he => hs he)
  have htmap := Finset.subtype_map_of_mem (fun e he => ht he)
  exact hsmap.symm.trans
    ((congrArg (Finset.map (Function.Embedding.subtype (· ∈ available))) hsub).trans htmap)

theorem weightOn_card_le (available s t : Finset E)
    (hs : s ⊆ available) (ht : t ⊆ available)
    (h : (∑ e ∈ s, weightOn available e) ≤ (∑ e ∈ t, weightOn available e)) :
    s.card ≤ t.card := by
  rw [weightOn_sum_eq available s hs, weightOn_sum_eq available t ht] at h
  have hc := weightFor_card_le ↥available _ _ h
  have hsCard : (s.subtype (· ∈ available)).card = s.card := by
    simpa using congrArg Finset.card (Finset.subtype_map_of_mem (fun e he => hs he))
  have htCard : (t.subtype (· ∈ available)).card = t.card := by
    simpa using congrArg Finset.card (Finset.subtype_map_of_mem (fun e he => ht he))
  rwa [hsCard, htCard] at hc

/-- The encoding size of the objective depends on the explicit family size. -/
theorem weightOn_sum_lt_bound (available s : Finset E) (hs : s ⊆ available) :
    (∑ e ∈ s, weightOn available e) < (available.card + 1) * 2 ^ available.card := by
  rw [weightOn_sum_eq available s hs, weightFor_sum_eq]
  simpa only [Fintype.card_coe] using total_lt_bound
    ((s.subtype (· ∈ available)).image (Fintype.equivFin ↥available))

end Available

end Sudoku.CanonicalWeights

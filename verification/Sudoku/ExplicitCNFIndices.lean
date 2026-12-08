import Sudoku.SparseCoverCNF
import Mathlib.Algebra.BigOperators.Fin

/-!
# Computable prefix-sum indices for the sparse-cover CNF

The input is an indexed list of incidence rows. Original set variables occupy
the first `m` positions. Each row then receives a consecutive interval for its
prefix counter. Both directions of the indexing equivalence are computable.

This module establishes executable finite-data operations and their semantic
correctness. Its size theorems are not a primitive-machine running-time bound.
-/

namespace Sudoku.ExplicitCNFIndices

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {n m : ℕ}

/-- The number of entries in all incidence rows. -/
def incidenceCount (rows : Fin n → List (Fin m)) : ℕ :=
  ∑ u, (rows u).length

/-- One counter bit per incidence, and one initial counter bit per row. -/
def auxiliaryCount (rows : Fin n → List (Fin m)) : ℕ :=
  ∑ u, ((rows u).length + 1)

/-- The number of original and auxiliary SAT variables. -/
def variableCount (rows : Fin n → List (Fin m)) : ℕ :=
  m + auxiliaryCount rows

/-- Start of a row's counter interval, relative to the auxiliary variables. -/
def rowOffset (rows : Fin n → List (Fin m)) (u : Fin n) : ℕ :=
  ∑ v : Fin u.val, ((rows (Fin.castLE u.isLt.le v)).length + 1)

/-- Prefix-sum flattening, without a chosen finite-type enumeration. -/
def variableEquiv (rows : Fin n → List (Fin m)) :
    SparseCoverCNF.Var rows ≃ Fin (variableCount rows) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finSigmaFinEquiv).trans finSumFinEquiv

@[simp] theorem variableEquiv_original (rows : Fin n → List (Fin m)) (i : Fin m) :
    (variableEquiv rows (Sum.inl i)).val = i.val := rfl

@[simp] theorem variableEquiv_auxiliary (rows : Fin n → List (Fin m))
    (u : Fin n) (j : Fin ((rows u).length + 1)) :
    (variableEquiv rows (Sum.inr ⟨u, j⟩)).val = m + rowOffset rows u + j.val := by
  change m + (finSigmaFinEquiv (⟨u, j⟩ : Σ u : Fin n,
    Fin ((rows u).length + 1))).val = _
  rw [finSigmaFinEquiv_apply]
  simp only [rowOffset, Nat.add_assoc]

theorem auxiliaryCount_eq (rows : Fin n → List (Fin m)) :
    auxiliaryCount rows = incidenceCount rows + n := by
  simp [auxiliaryCount, incidenceCount, Finset.sum_add_distrib]

theorem variableCount_eq (rows : Fin n → List (Fin m)) :
    variableCount rows = m + n + incidenceCount rows := by
  rw [variableCount, auxiliaryCount_eq]
  omega

theorem rowOffset_bound (rows : Fin n → List (Fin m))
    (u : Fin n) (j : Fin ((rows u).length + 1)) :
    m + rowOffset rows u + j.val < variableCount rows := by
  simpa using (variableEquiv rows (Sum.inr ⟨u, j⟩)).isLt

theorem auxiliary_disjoint (rows : Fin n → List (Fin m))
    (u v : Fin n) (i : Fin ((rows u).length + 1))
    (j : Fin ((rows v).length + 1))
    (h : rowOffset rows u + i.val = rowOffset rows v + j.val) : u = v := by
  have he : variableEquiv rows (Sum.inr ⟨u, i⟩) =
      variableEquiv rows (Sum.inr ⟨v, j⟩) := by
    apply Fin.ext
    simp only [variableEquiv_auxiliary]
    omega
  exact congrArg Sigma.fst (Sum.inr.inj ((variableEquiv rows).injective he))

/-- A fully computable finite CNF on explicit natural-number variable indices. -/
def encode (rows : Fin n → List (Fin m)) : SAT.CNF (Fin (variableCount rows)) :=
  SparseCoverCNF.rename (variableEquiv rows) (SparseCoverCNF.encode rows)

theorem eval_encode (rows : Fin n → List (Fin m))
    (a : Fin (variableCount rows) → Bool) :
    (encode rows).eval a = (SparseCoverCNF.encode rows).eval (a ∘ variableEquiv rows) :=
  SparseCoverCNF.eval_rename _ _ _

theorem satisfiable_encode_iff (rows : Fin n → List (Fin m)) :
    SAT.Satisfiable (encode rows) ↔ SAT.Satisfiable (SparseCoverCNF.encode rows) :=
  SparseCoverCNF.satisfiable_rename_equiv _ _

theorem satisfiable_iff_sum (rows : Fin n → List (Fin m)) :
    SAT.Satisfiable (encode rows) ↔
      ∃ x : Fin m → Bool, ∀ u, ∑ i : Fin (rows u).length,
        (x ((rows u).get i)).toNat = 1 := by
  rw [satisfiable_encode_iff, SparseCoverCNF.satisfiable_iff_sum]

theorem satisfiable_iff (rows : Fin n → List (Fin m)) :
    SAT.Satisfiable (encode rows) ↔
      ∃ x : Fin m → Bool, ∀ u, ∃! i : Fin (rows u).length,
        x ((rows u).get i) = true := by
  rw [satisfiable_encode_iff, SparseCoverCNF.satisfiable_iff]

theorem width_encode (rows : Fin n → List (Fin m)) :
    SAT.WidthAtMost 3 (encode rows) :=
  SparseCoverCNF.width_rename _ _ (SparseCoverCNF.width_encode rows)

theorem card_encode_le (rows : Fin n → List (Fin m)) :
    (encode rows).card ≤ 4 * incidenceCount rows + 2 * n := by
  simpa [incidenceCount, encode] using
    (SparseCoverCNF.card_rename_le (variableEquiv rows) (SparseCoverCNF.encode rows)).trans
      (SparseCoverCNF.card_encode_le_expanded rows)

end Sudoku.ExplicitCNFIndices

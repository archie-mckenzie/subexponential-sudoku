import Sudoku.SmallCoverDPQueryRuntime
import Sudoku.SmallCoverDPFamilySemantics

/-!
# Correctness and uniform runtime of the executing weighted-cover query

Candidate identities are arbitrary stable values, so this specializes
directly to the global `Fin m` identifiers used by canonical weights. The
same finite primitive program handles every selection word; the semantic
statement uses the original candidates and their original weights.
-/

namespace Sudoku.SmallCoverDPQueryCorrectness

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilySemantics (mask masks records selected)

variable {E : Type*} [DecidableEq E] {N : ℕ}

theorem compatible_records (edge : E → Finset (Fin N)) (words : E → List Bool)
    (states : List (Finset (Fin N))) (target : Finset (Fin N)) (family : List E)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states) :
    SmallCoverDPFamilyExecution.Compatible (masks states) (mask target) (records edge words family) := by
  intro pair hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  refine ⟨by simp [mask], ?_⟩
  intro key hk
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
  refine ⟨by simp [mask], ?_⟩
  rw [show SmallCoverDPCellProgram.differenceWord (mask s) (mask (edge e)) =
    mask (s \ edge e) from PreprocessingBits.mask_difference id s (edge e)]
  exact List.mem_map.mpr ⟨s \ edge e, hclosed e he s hs, rfl⟩

/-- One fixed primitive program decides the restricted weighted-cover query
within a polynomial bit bound uniform over all membership/recovery words.
The strict sentinel bound is only a semantic condition on the binary budget. -/
theorem query_correct_uniform (sentinel : List Bool) (edge : E → Finset (Fin N))
    (words : E → List Bool) (weight : E → ℕ)
    (hweight : ∀ e, BinaryArithmetic.toNat (words e) = weight e)
    (states : List (Finset (Fin N))) (target : Finset (Fin N))
    (family : List E) (selection budget : List Bool) (W : ℕ)
    (hclosed : ∀ e ∈ family, ∀ s ∈ states, s \ edge e ∈ states)
    (htarget : target ∈ states) (hselection : selection.length = family.length)
    (hsentinel : sentinel.length ≤ W) (hbudgetWidth : budget.length ≤ W)
    (hwordWidth : ∀ e ∈ family, (words e).length ≤ W)
    (hbudget : BinaryArithmetic.toNat budget < BinaryArithmetic.toNat sentinel) :
    ∃ answer : Bool,
      (SqrtLogSpace.GuardedCompiler.primitive SmallCoverDPQueryProgram.program).OutputsInTime
        (SmallCoverDPQueryProgram.input sentinel (masks states) (mask target)
          (records edge words family) selection budget)
        answer (7 * SmallCoverDPQueryRuntime.uniformBudget family.length states.length N W) ∧
      (answer = true ↔ ∃ chosen : List E,
        chosen.Sublist (selected target edge family selection).reverse ∧
        target ⊆ SmallCoverDP.covered edge chosen ∧
        SmallCoverDP.cost weight chosen ≤ BinaryArithmetic.toNat budget) := by
  have hm : ∀ key ∈ masks states, key.length ≤ N := by
    intro key hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hk
    simp [mask]
  have hc := compatible_records edge words states target family hclosed
  have hlen : selection.length = (records edge words family).length := by
    simpa [records] using hselection
  have ht : mask target ∈ masks states := List.mem_map.mpr ⟨target, htarget, rfl⟩
  have hw : ∀ p ∈ records edge words family, p.2.length ≤ W := by
    intro pair hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hwordWidth e he
  obtain ⟨bits, hbits, hrun⟩ := SmallCoverDPQueryRuntime.primitive_query_uniform
    sentinel (masks states) (mask target) (records edge words family) selection budget
    N W hm hc hlen ht hsentinel hbudgetWidth hw
  have hword : bits = SmallCoverDPCapped.wordValue sentinel edge words
      (selected target edge family selection).reverse target := by
    have hs := SmallCoverDPFamilySemantics.final_lookup sentinel edge words states target
      family selection hclosed target htarget
    change (SmallCoverDPQueryProgram.finalTable sentinel (masks states) (mask target)
      (records edge words family) selection).lookup (mask target) = _ at hs
    exact Option.some.inj (hbits.symm.trans hs)
  refine ⟨SmallCoverDPQueryReadout.answer bits budget, ?_, ?_⟩
  · simpa [records, masks] using hrun
  · simp only [SmallCoverDPQueryReadout.answer, decide_eq_true_eq, hword]
    exact SmallCoverDPCapped.wordValue_correct sentinel edge words weight hweight
      (selected target edge family selection).reverse target (BinaryArithmetic.toNat budget) hbudget

end Sudoku.SmallCoverDPQueryCorrectness

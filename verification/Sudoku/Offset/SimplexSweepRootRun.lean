import Sudoku.Offset.SimplexSweepCore
import Sudoku.Offset.SimplexSweepGreedy

/-! The candidate numbering preserves the tie-breaks of the greedy machine.
The machine scans precisely the distinct fingerprints produced by the
weighted subset DP. -/
namespace Sudoku.Frontier.SimplexSweep

open Finset CanonicalCover
open PackedExceptionSchedule (ell degree)
open private order from Sudoku.Offset.PackedExceptionCanonical

variable {b : ℕ}

noncomputable section

local instance : LinearOrder (Candidate b) := order b
local instance : LE (Candidate b) := (order b).toLE

def numbering (b : ℕ) : Candidate b ≃o Fin (b^6) where
  toEquiv := InputIndices.candidateEquiv b
  map_rel_iff' := Iff.rfl

def fingerprints (B : Board b) (R U : Finset (Candidate b)) :=
  (SmallFamilyEnumeration.enumerate (PackedExceptionCanonical.eligible B R U)
    candidateEdge (PackedExceptionWeight.weight (tie b) (tie b)) univ 4 (ell (size b))).1.toFinset

theorem fingerprints_spec (B : Board b) (R U : Finset (Candidate b)) (h : scheduled b) :
    (fingerprints B R U).card ≤ degree (size b)^ell (size b) ∧
    ∀ row ∈ fingerprints B R U, row.card ≤ ell (size b) := by
  let P := PackedExceptionCanonical.eligible B R U
  let w := PackedExceptionWeight.weight (tie b) (tie b)
  have sep : Separates P w := PackedExceptionWeight.separates _ _ _
  have covers : ∀ a ∈ P, candidateEdge a ⊆ univ := fun _ _ => subset_univ _
  have width : ∀ a ∈ P, (candidateEdge a).card ≤ 4 := fun a _ => (candidateEdge_card a).le
  unfold fingerprints
  rw [SmallFamilyEnumeration.enumerate_correct P candidateEdge w sep univ 4 _ covers width]
  constructor
  · apply (small_family_card_le_binomial P candidateEdge w sep univ 4 _ covers width).trans
    have budget := ContainerEntropy.four_uniform_budget (size b) (ell (size b)) (ell_pos _) h.1
    simpa only [card_univ, card_requirement, degree, size] using budget.le
  · exact fun _ ha => (mem_filter.mp ha).2

theorem ell_m (h : scheduled b) : ell (size b) ≤ b^6 := by
  have pos : 0 < b := by
    by_contra! hb
    have hcap := (ell_pos _).trans_le (ell_cap h)
    simp [Nat.eq_zero_of_le_zero hb] at hcap
  exact (ell_cap h).trans (Nat.pow_le_pow_right pos (by decide))

open OAI.Algorithms.SubexponentialSAT BitProgram
open GreedyAllFingerprintsProgram GreedyAllFingerprintsCorrectness
open GreedyAllFingerprintsExecution SimplexSweepGreedy

def rootInput (B : Board b) (R U : Finset (Candidate b)) : GreedyRoundProgram.Data :=
  indexedInput (numbering b) (PackedExceptionCanonical.eligible B R U) (fingerprints B R U)
    (ell (size b)) (degree (size b))

theorem primitive_roots (B : Board b) (R U : Finset (Candidate b)) (h : scheduled b) :
    ∃ (out : GreedyRoundProgram.Data) (records : List (List Bool)),
      records.length ≤ degree (size b)^ell (size b) ∧
      out.stacks Native.Port.output = Encoding.encodeList id records ∧
      liftRows (numbering b).symm (records.map (decode (m := b^6))).toFinset = roots B R U ∧
      Computation.RunsIn (primitive Native.program).step
        (cap (b^6) (degree (size b)^ell (size b)))
        (primitiveCfg Native.program ((rootInput B R U).withPC (some Native.program.entry)))
        (primitiveCfg Native.program (out.withPC none)) := by
  obtain ⟨hr, hs⟩ := fingerprints_spec B R U h
  obtain ⟨out, records, hc, hb, hout, he⟩ := primitive_containers (numbering b)
    (PackedExceptionCanonical.eligible B R U) (fingerprints B R U)
    (ell (size b)) (degree (size b)) (ell_pos _) (ell_m h) hr hs
  refine ⟨out, records, hc.trans hr, hb, ?_, he⟩
  unfold roots
  split
  · exact hout
  · contradiction

end

end Sudoku.Frontier.SimplexSweep

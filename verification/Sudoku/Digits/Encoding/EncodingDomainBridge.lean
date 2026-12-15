import Sudoku.Digits.Encoding.EncodingSudoku
import Sudoku.Digits.Encoding.CSPDomains

/-! The ordered list of symbols at each cell of a container, and its
restricted Sudoku decision semantics. Shared by the fixed-width encodings. -/

namespace Sudoku.Frontier.EncodingLeaf

open Domains

variable {b : ℕ}

abbrev Leaf (b : ℕ) := Finset (Finset (Requirement b))

def lists (C : Leaf b) := candidateLists (Sudoku.BinaryCSP.placements C)

private theorem placements_subset (board : Board b) (K : Leaf b)
    (hK : K ⊆ SetCoverReduction.setFamily board) :
    BinaryCSP.placements K ⊆ compatibleCandidates board := by
  intro e he
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (hK ((BinaryCSP.mem_placements K e).mp he))
  exact SetCoverReduction.candidateEdge_injective heq ▸ ha

theorem containerIndexFeasible_iff (board : Board b) (K : Leaf b)
    (hK : K ⊆ SetCoverReduction.setFamily board) :
    (∃ ix : (c : Cell b) → Fin (lists K c).length,
      ∀ c d, ¬ indexConflict (lists K) c (ix c) d (ix d)) ↔
      SparseCoverApplication.RestrictedSolution board K := by
  unfold lists
  rw [availableIndexFeasible_iff board _ (placements_subset board K hK)]
  rw [BinaryCSP.restricted_iff_retained]
  simp only [BinaryCSP.mem_placements, BinaryCSP.mem_domain]

end Sudoku.Frontier.EncodingLeaf

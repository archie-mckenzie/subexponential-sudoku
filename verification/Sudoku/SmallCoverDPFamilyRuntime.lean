import Sudoku.SmallCoverDPFamilyExecution

/-! Uniform polynomial bit bounds for all iterations of the fixed DP loop. -/

namespace Sudoku.SmallCoverDPFamilyRuntime

open OAI.Algorithms.SubexponentialSAT
open SmallCoverDPFamilyProgram SmallCoverDPFamilyBounds SmallCoverDPFamilyExecution
open SmallCoverDPFamilyStep (nextTable bodyBudget)

/-- The bound is polynomial in family size, table size, mask width and
binary objective width. It permits one additional padding bit per candidate. -/
theorem loopBudget_le (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (B K W : ℕ)
    (hmcount : masks.length ≤ B) (htcount : table.length ≤ B)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (ht : Width K W table)
    (hcomplete : Complete masks table) (hcompatible : Compatible masks target family)
    (hY : target.length ≤ K)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    loopBudget masks target family selection table ≤
      1 + family.length * (100001 * (B + 1) ^ 2 * (K + W + family.length + 2)) := by
  induction family generalizing table selection W with
  | nil => simp [loopBudget]
  | cons pair rest ih =>
    rcases pair with ⟨edge, weight⟩
    have hw' : weight.length ≤ W := hw (edge, weight) (by simp)
    obtain ⟨hwidth, hclosed⟩ := hcompatible (edge, weight) (by simp)
    have he : edge.length ≤ K := hwidth.le.trans hY
    have hv := valid_of_complete masks table edge hcomplete hclosed
    have hb := SmallCoverDPFamilyStep.bodyBudget_le masks target table edge weight
      B K W hmcount htcount hm ht he hY hw' hv
    let next := nextTable masks target table edge weight (selection.head?.getD false)
    have hncount : next.length ≤ B := by
      unfold next nextTable
      split
      · simpa [updatedTable] using hmcount
      · exact htcount
    have hnwidth : Width K (W + 1) next := by
      unfold next nextTable
      split
      · exact updated_width masks table edge weight K W hm ht hw'
      · exact width_mono ht (by omega)
    have hncomplete : Complete masks next :=
      next_complete masks target table edge weight _ hcomplete
    have hc : Compatible masks target rest :=
      fun p hp => hcompatible p (by simp [hp])
    have hweights : ∀ pair ∈ rest, pair.2.length ≤ W + 1 := by
      intro pair hp
      exact (hw pair (by simp [hp])).trans (by omega)
    have hi := ih selection.tail next (W + 1) hncount hnwidth hncomplete hc hweights
    have hpower : 1 ≤ (B + 1) ^ 2 := by
      have hp : 0 < (B + 1) ^ 2 := by positivity
      omega
    have hfactor : 1 ≤ (B + 1) ^ 2 * (K + W + (rest.length + 1) + 2) := by
      simpa using Nat.mul_le_mul hpower
        (show 1 ≤ K + W + (rest.length + 1) + 2 by omega)
    have hb' : bodyBudget masks target table edge weight ≤
        100000 * (B + 1) ^ 2 * (K + W + (rest.length + 1) + 2) :=
      hb.trans (Nat.mul_le_mul_left _ (by omega))
    have hi' : loopBudget masks target rest selection.tail next ≤
        1 + rest.length *
          (100001 * (B + 1) ^ 2 * (K + W + (rest.length + 1) + 2)) := by
      have ha : K + (W + 1) + rest.length + 2 = K + W + (rest.length + 1) + 2 := by omega
      simpa only [ha] using hi
    simp only [loopBudget, List.length_cons]
    change bodyBudget masks target table edge weight + 1 +
      loopBudget masks target rest selection.tail next ≤ _
    nlinarith

def familyBudget (M B K W : ℕ) : ℕ :=
  7 * (M * (2 * K + 2 * W + 2)) + 8 +
    M * (100001 * (B + 1) ^ 2 * (K + W + M + 2))

/-- A uniform bound for the compiled source execution, including its final
halt. In particular it does not depend on which recovery bits are selected. -/
theorem sourceBudget_le (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (B K W : ℕ)
    (hmcount : masks.length ≤ B) (htcount : table.length ≤ B)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (ht : Width K W table)
    (hcomplete : Complete masks table) (hcompatible : Compatible masks target family)
    (hY : target.length ≤ K)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    7 * (Subexp.SelectorProgram.rawRecords family).length + 7 +
      loopBudget masks target family selection table ≤ familyBudget family.length B K W := by
  have hf : ∀ pair ∈ family, pair.1.length ≤ K ∧ pair.2.length ≤ W := by
    intro pair hp
    exact ⟨(hcompatible pair hp).1.le.trans hY, hw pair hp⟩
  have hl := AssociativeScanBound.rawRecords_length_le K W family hf
  have hb := loopBudget_le masks target family selection table B K W
    hmcount htcount hm ht hcomplete hcompatible hY hw
  unfold familyBudget
  omega

end Sudoku.SmallCoverDPFamilyRuntime

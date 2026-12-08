import Sudoku.Digits.MaskCNF.DomainRank
import Sudoku.Digits.MaskCNF.Number
import Sudoku.Digits.Bounds.LeafRateDigitRecords

/-! The contiguous numbering of the physical digit encoder uses exactly
the original number of selector and prefix variables. Cell and symbol
labels are transported through the executable row-major equivalences. -/
namespace Sudoku.Frontier.DigitWireDimension

open InputIndices DigitWireDomain LeafRateDigitRecords
open scoped BigOperators

private theorem enabled_iff_mem {b : ℕ} (bits : List Bool) (hlen : bits.length = b^6)
    (c : Cell b) (s : Symbol b) :
    enabled b bits (cellEquiv b c).val (coordEquiv b s).val = true ↔
      (c,s) ∈ BinaryCSP.placements (leafOfRecord b bits.reverse) := by
  let j := candidateEquiv b (c,s)
  have hj : j.val < bits.length := by simpa only [hlen] using j.isLt
  have hbit : enabled b bits (cellEquiv b c).val (coordEquiv b s).val = true ↔
      j ∈ FinMaskSelection.decode (b^6) bits := by
    change bits[j.val]?.getD false = true ↔ _
    rw [FinMaskSelection.mem_decode, RecoveryProgramMask.mem_selected_at _ _ hj,
      List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hbit, BinaryCSP.mem_placements]
  change _ ↔ candidateEdge (c,s) ∈ (FinMaskSelection.decode (b^6) bits.reverse.reverse).image
    (fun i => candidateEdge ((candidateEquiv b).symm i))
  rw [List.reverse_reverse]
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨j, h, by simp [j]⟩
  · intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
    have eq : i = j := (candidateEquiv b).symm.injective
      (by simpa [j] using SetCoverReduction.candidateEdge_injective e)
    exact eq ▸ hi

private theorem range_filter_length (f : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter f).length = ∑ i : Fin n, if f i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc, ih]
    by_cases h : f n <;> simp [h]

theorem degree_eq_length {b : ℕ} (bits : List Bool) (hlen : bits.length = b^6)
    (c : Cell b) : degree b bits (cellEquiv b c).val =
      (Digits.lists (leafOfRecord b bits.reverse) c).length := by
  let C := BinaryCSP.placements (leafOfRecord b bits.reverse)
  have hnodup : (Domains.candidateLists C c).Nodup :=
    ((List.nodup_finRange b).product (List.nodup_finRange b)).filter _
  have hlen' : (Domains.candidateLists C c).length =
      ∑ s : Symbol b, if (c,s) ∈ C then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup hnodup, Finset.sum_boole]
    congr 1
    ext s
    simp
  change ((List.range (b^2)).filter (enabled b bits (cellEquiv b c).val)).length =
    (Domains.candidateLists C c).length
  rw [range_filter_length, ← (coordEquiv b).sum_comp, hlen']
  apply Finset.sum_congr rfl
  intro s _
  simp only [enabled_iff_mem bits hlen c s, C]

/-- Uniform over arbitrary masks, including empty domains. -/
theorem base_eq_variables (k b : ℕ) (bits : List Bool) (hlen : bits.length = b^6) :
    DigitWireMembershipNumber.base k
      (fun i => EncodingSize.digitRadix k (degree b bits i)) (b^4) =
      LeafRateDigitsSudoku.variableCount k (leafOfRecord b bits.reverse) := by
  rw [DigitWireMembershipNumber.base_eq_card, EncodingSize.card_digitVar]
  change _ = Fintype.card (EncodingSize.DigitVar k _)
  rw [EncodingSize.card_digitVar, ← (cellEquiv b).sum_comp]
  simp only [Fintype.card_fin, card_cell, degree_eq_length bits hlen]

end Sudoku.Frontier.DigitWireDimension

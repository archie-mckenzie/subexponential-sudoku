import OAI.Algorithms.SubexponentialSAT.SqrtLog.SquarefreeMask
import Sudoku.SmallCoverDPFamilySemantics

/-!
# The generated target words are the DP's full-universe keys

Both encoders list the membership bits in increasing `Fin U` order. No
reversal, change of indexing, normalization, or physical conversion is needed
between the retained target stream and the weighted-DP state basis.
-/

namespace Sudoku.OuterTargetMask

open OAI.Algorithms.SubexponentialSAT

variable {U : ℕ}

theorem encodeMask_eq_mask (s : Finset (Fin U)) :
    SqrtLog.Squarefree.encodeMask s = SmallCoverDPFamilySemantics.mask s := rfl

theorem encoded_eq_masks (ss : List (Finset (Fin U))) :
    ss.map SqrtLog.Squarefree.encodeMask = SmallCoverDPFamilySemantics.masks ss := rfl

theorem encodeMask_injective :
    Function.Injective (SqrtLog.Squarefree.encodeMask (n := U)) :=
  SmallCoverMaskSemantics.mask_injective U

theorem encodeMask_eq_iff (s t : Finset (Fin U)) :
    SqrtLog.Squarefree.encodeMask s = SqrtLog.Squarefree.encodeMask t ↔ s = t :=
  encodeMask_injective.eq_iff

theorem encoded_nodup (ss : List (Finset (Fin U))) (hss : ss.Nodup) :
    (ss.map SqrtLog.Squarefree.encodeMask).Nodup :=
  hss.map encodeMask_injective

theorem masks_nodup (ss : List (Finset (Fin U))) (hss : ss.Nodup) :
    (SmallCoverDPFamilySemantics.masks ss).Nodup := by
  rw [← encoded_eq_masks]
  exact encoded_nodup ss hss

theorem encoded_length (ss : List (Finset (Fin U))) :
    (ss.map SqrtLog.Squarefree.encodeMask).length = ss.length := by
  simp only [List.length_map]

theorem encoded_width (ss : List (Finset (Fin U))) (word : List Bool)
    (hword : word ∈ ss.map SqrtLog.Squarefree.encodeMask) : word.length = U := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hword
  exact SqrtLog.Squarefree.encodeMask_length s

theorem masks_width (ss : List (Finset (Fin U))) (word : List Bool)
    (hword : word ∈ SmallCoverDPFamilySemantics.masks ss) : word.length = U := by
  rw [← encoded_eq_masks] at hword
  exact encoded_width ss word hword

theorem mem_encoded_iff (ss : List (Finset (Fin U))) (s : Finset (Fin U)) :
    SqrtLog.Squarefree.encodeMask s ∈ ss.map SqrtLog.Squarefree.encodeMask ↔ s ∈ ss := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact (encodeMask_injective he) ▸ ht
  · intro h
    exact List.mem_map.mpr ⟨s, h, rfl⟩

end Sudoku.OuterTargetMask

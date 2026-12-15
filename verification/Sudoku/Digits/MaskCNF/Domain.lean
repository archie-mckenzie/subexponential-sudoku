import Sudoku.Digits.MaskCNF.DomainRank
import Sudoku.Digits.MaskCNF.DomainPeer
import Sudoku.Digits.MaskCNF.DomainCover

/-! Linear cell indices and ranks among the enabled bits of a cell give the
binary constraints used by digit selectors. -/

namespace Sudoku.Frontier.DigitWireDomain

open InputIndices

def bad (b : ℕ) (bits : List Bool) (c i d j : ℕ) : Prop :=
  peer b c d ∧ symbolAt b bits c i = symbolAt b bits d j

instance (b : ℕ) (bits : List Bool) (c i d j : ℕ) : Decidable (bad b bits c i d j) := by
  unfold bad; infer_instance

/-- Choosing one enabled-symbol rank per cell avoids every forbidden pair
exactly when the physical candidate mask contains a budgeted cover. -/
theorem feasible_iff_cover (b : ℕ) (bits : List Bool) (hlen : bits.length = b^6) :
    (∃ pick : (c : Fin (b^4)) → Fin (degree b bits c.val),
      ∀ c d, ¬ bad b bits c.val (pick c).val d.val (pick d).val) ↔
      SudokuContainerFormulas.BoundedCover b (FinMaskSelection.decode (b^6) bits) := by
  rw [← placements_iff_cover b bits hlen]
  constructor
  · rintro ⟨pick, hvalid⟩
    let num (c : Cell b) := cellEquiv b c
    let s (c : Cell b) : Fin (b^2) :=
      ⟨symbolAt b bits (num c).val (pick (num c)).val, symbolAt_lt (pick (num c)).isLt⟩
    let f : Completion b := fun c => (coordEquiv b).symm (s c)
    have hs (c : Cell b) : coordEquiv b (f c) = s c := (coordEquiv b).apply_symm_apply _
    refine ⟨f, ?_, ?_⟩
    · intro c
      change enabled b bits (num c).val (coordEquiv b (f c)).val = true
      rw [hs]
      exact enabled_symbolAt (pick (num c)).isLt
    · intro c d hp heq
      apply hvalid (num c) (num d)
      refine ⟨(peer_cellEquiv c d).mpr hp, ?_⟩
      exact congrArg Fin.val ((hs c).symm.trans ((congrArg (coordEquiv b) heq).trans (hs d)))
  · rintro ⟨f, hbit, hvalid⟩
    let atCell (i : Fin (b^4)) := (cellEquiv b).symm i
    let sym (i : Fin (b^4)) := coordEquiv b (f (atCell i))
    have he (i : Fin (b^4)) : enabled b bits i.val (sym i).val = true := by
      have h := hbit (atCell i)
      change enabled b bits (cellEquiv b (atCell i)).val (sym i).val = true at h
      simpa [atCell] using h
    let pick (i : Fin (b^4)) : Fin (degree b bits i.val) :=
      ⟨rank b bits i.val (sym i).val, rank_lt_degree_of_enabled (sym i).isLt (he i)⟩
    have hs (i : Fin (b^4)) : symbolAt b bits i.val (pick i).val = (sym i).val :=
      symbolAt_rank_of_enabled (sym i).isLt (he i)
    refine ⟨pick, ?_⟩
    rintro i j ⟨hp, heq⟩
    rw [hs, hs] at heq
    apply hvalid (atCell i) (atCell j)
    · apply (peer_cellEquiv _ _).mp
      simpa [atCell] using hp
    · exact (coordEquiv b).injective (Fin.ext heq)

end Sudoku.Frontier.DigitWireDomain

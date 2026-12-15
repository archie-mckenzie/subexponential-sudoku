import Sudoku.Offset.OffsetModuliProblem
import Sudoku.Offset.OffsetModuliFast
import Sudoku.Offset.OffsetPrePick
import Sudoku.Offset.SimplexResidueRange
import Sudoku.Offset.SimplexSmall

/-! Interface for a single modular computation on a nonempty catalogue.
The join may use any alignment that preserves its total. Neither that
alignment nor the choice of default catalogue element occurs on the wire. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset OffsetPre SimplexSize SimplexCallRoot ThirdDigitJoin
open DigitMask (blank)
open SimplexResidueRootRun (first second padded_card)
open SimplexSearch (ready large)
open scoped Classical
noncomputable section

variable {good : ℕ → Prop}
abbrev axis (y : Live good) := kOf (side y)
abbrev RingAt (y : Live good) (j : ℕ) :=
  Scalar (u (axis y)) j (first 64 (axis y) (side y)) (second 64 (axis y) (side y))
abbrev mapAt (y : Live good) (j : ℕ) :=
  reduce (u (axis y)) j (first 64 (axis y) (side y)) (second 64 (axis y) (side y))
abbrev allowed (y : Live good) := start (side y) (word y)

def response (y : Live good) (d : LayoutAt y) (j : ℕ) : RingAt y j :=
  mapAt y j (SimplexResidueRoot.total (blank (side y)) ∅ ∅ (allowed y) d.primary d.form univ)

def hits (y : Live good) :=
  univ.filter fun f => Joint (blank (side y)) ∅ ∅ f ∧ candidateSet f ⊆ allowed y ∩ univ

theorem hits_iff (y : Live good) :
    (hits y).card ≠ 0 ↔ NativeSudokuDecision.answer (side y) (word y) = true := by
  rw [answer_iff, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty,hits,feasible,allowed,Joint,Pins]

theorem live_of_yes (r : Sparse good)
    (ha : NativeSudokuDecision.answer r.val.1 r.val.2 = true) : Nonempty (CatalogAt r) := by
  obtain ⟨f,sol,sub⟩ := (answer_iff ..).mp ha
  have left : CauchyJoin.LeftOK (blank r.val.1) ∅ ∅ (start r.val.1 r.val.2 ∩ univ) f :=
    ((CauchyJoin.compatible _ _ _ _ _).mpr
      ⟨⟨sol,by simp [Pins]⟩,by simpa using sub⟩).1
  exact ⟨SimplexBandCatalog.choose f left⟩

variable {y : Live good} {d : LayoutAt y} {j : ℕ}

theorem read_response (hy : ready (side y)) (prep : d.Prepared (allowed y)) (j : ℕ) :
    extract (response y d j) (∑ i, d.primary i) (2*∑ i, d.secondary i) =
      ((hits y).card : ZMod (modulus (u (axis y)) j)) := by
  have w := SimplexResidueMarkers.widths d (padded_card (large hy) _)
  apply extract_eq _ _ w.1 w.2
  rw [SimplexResidueRoot.toQ_total prep (group (axis y))]
  exact d.count (blank (side y)) ∅ ∅ (allowed y) (prep.covers (blank (side y)) ∅ ∅) univ

/-- Any independently constructed active set, catalogue labels, weights
and matrix may be used once their join agrees with the integral total. -/
theorem response_eq {W : SimplexCall.Pool} {I : Type} [Fintype I] [DecidableEq I]
    (active : Finset W.X) (t : ∀ x, W.OptionAt x → RingAt y j)
    (A : SimplexCall.Pick W → Matrix (I ⊕ Empty) (I ⊕ Empty) (RingAt y j))
    (agree : mapAt y j (SimplexResidueRoot.total (blank (side y)) ∅ ∅ (allowed y)
      d.primary d.form univ) = SimplexCall.join (W := W) active t A A) :
    response y d j = SimplexCall.join (W := W) active t A A := agree

def initial (prep : d.Prepared (allowed y)) (z : CatalogAt y.val) (j : ℕ) :=
  SimplexResidueRoot.start prep z (group (axis y)) (axis y) (mapAt y j)

theorem initial_eq (prep : d.Prepared (allowed y)) (z : CatalogAt y.val) (j : ℕ) :
    let a := initial prep z j
    response y d j = SimplexCall.join (W := pool z) a.1.active a.2.1 a.2.2.val a.2.2.val :=
  (initial prep z j).2.2.property.2.2

end
end Sudoku.Frontier.OffsetModuli

import Sudoku.Digits.Batch.Total
import Sudoku.Digits.Decision.Interface
import Sudoku.Digits.Recovery.Bound

/-! The linked raw query returns the native answer on every query, including
board sizes at which the parameter guard selects its single-container fallback. -/

namespace Sudoku.Frontier.DigitDecisionTotal

open OAI.Algorithms.SubexponentialSAT BitProgram
open DigitDecisionInterface
open DigitLeafCount (universeSize)

variable {k r s l : ℕ}

noncomputable def bit (e : Encoder k) (b : ℕ) (w : List Bool) : Bool :=
  decide (0 < SAT.count (e.formula b w))

def wire (e : Encoder k) (b : ℕ) (w : List Bool) : List Bool :=
  Encoding.encodeCNF (e.formula b w)

/-- The disjunction includes every record at its physical multiplicity and
therefore also handles the empty stream. -/
theorem any_correct (hk : 0 < k) (e : Encoder k) (b : ℕ) (mask : List Bool)
    (ws : List (List Bool)) (hlen : ∀ w ∈ ws, w.length = b^6)
    (hfamily : SudokuContainerFormulas.decoded b ws =
      DigitMask.family b (LeafRateDigitSchedule.ell k (universeSize b)) mask) :
    ws.any (bit e b) = NativeSudokuDecision.answer b mask := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, ← DigitMask.result_iff k hk b _ (LeafRateDigitSchedule.ell_pos ..) mask ws hfamily]
  refine exists_congr fun w => ?_
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, (e.correct b w (hlen w hw)).mp
      ((SAT.count_pos_iff _).mp (of_decide_eq_true h))⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, decide_eq_true ((SAT.count_pos_iff _).mpr
      ((e.correct b w (hlen w hw)).mpr h))⟩

/-- Source totality for the same fixed decision table used by the eventual
runtime theorem, with the original immutable recovery context on input. -/
theorem total (hk : 0 < k) (g : Generator k) (e : Encoder k)
    (sat : Program r s l)
    (hall : ∀ v : ℕ, ∀ F : SAT.CNF (Fin v), SAT.WidthAtMost (max 3 (2*k)) F →
      ∃ t : ℕ, ∃ f : StructuredProgram.State r s,
        Trace sat t (initial sat (Encoding.encodeCNF F)) (f.withPC none) ∧
        f.stacks sat.outputStack = [decide (0 < SAT.count F)]) :
    DigitRecoveryBound.Total (DigitBatch.program g.program e.program sat) := by
  intro b nb mask hv hnb hm
  obtain ⟨ws,t,f,ht,hw,_,hlen,hfamily,_⟩ := g.source b nb mask hv hnb hm
  have enc w (h : w ∈ ws) : DigitBatch.WordTotal e.program w.reverse (wire e b w) := by
    obtain ⟨u,a,ha,hword,_⟩ := e.source b w (hlen w h)
    exact ⟨u,a,ha,hword⟩
  have leaf w (h : w ∈ ws) : DigitBatch.HeadTotal sat (wire e b w) (bit e b w) := by
    obtain ⟨u,a,ha,hword⟩ := hall _ _ (e.width b w (hlen w h))
    exact ⟨u,a,ha,by rw [hword]; rfl⟩
  obtain ⟨u,a,ha,hout⟩ := DigitBatch.source_total g.program e.program sat
    (SudokuRecoveryInputProgram.context b nb ++ mask) ws (wire e b) (bit e b)
    (b^6) hlen ⟨t,f,ht,hw⟩ enc leaf
  refine ⟨u,a,ha,?_⟩
  rw [hout, any_correct hk e b mask ws hlen hfamily]
  rfl

end Sudoku.Frontier.DigitDecisionTotal

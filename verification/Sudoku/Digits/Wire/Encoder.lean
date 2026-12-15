import Sudoku.Digits.Decision.Interface
import Sudoku.Digits.Wire.Dimension
import Sudoku.Digits.MaskCNF.Formula

/-! Connect the emitter's contiguous numeric variables and forward mask to the
SAT family and physical reversed records used by the decision pipeline. -/
namespace Sudoku.Frontier.DigitWire

open OAI.Algorithms.SubexponentialSAT BitProgram DigitWireMembership

/-- Package a measured one-word instruction table; the semantic and cardinal
bounds come from the numeric leaf, for every global placement mask. -/
def pack {k r s l : ℕ} (hk : 0 < k) (p : Program r s l) (C d : ℕ)
    (run : ∀ b (bits : List Bool), bits.length = b^6 →
      ∃ t, ∃ f : StructuredProgram.State r s,
        Trace p t (initial p bits) (f.withPC none) ∧
        f.stacks p.outputStack = Encoding.encodeCNF (formula k b bits) ∧
        t ≤ C * (b+1)^d) : DigitDecisionInterface.Encoder k where
  r := r
  s := s
  l := l
  program := p
  numVars := fun b w => varCount k b w.reverse
  formula := fun b w => formula k b w.reverse
  coeff := C
  power := d
  source b w h := run b w.reverse (by simpa using h)
  width b w _ := width_formula k b w.reverse
  size b w h := by
    have e := DigitWireDimension.base_eq_variables k b w.reverse (by simpa using h)
    rw [List.reverse_reverse] at e
    change DigitWireMembershipNumber.base k (fun i => EncodingSize.digitRadix k
      (DigitWireDomain.degree b w.reverse i)) (b^4) ≤ _
    rw [e]
    omega
  correct b w h := (satisfiable_iff_cover k b hk w.reverse (by simpa using h)).trans
    (DigitMask.record_cover_iff k hk b w).symm

end Sudoku.Frontier.DigitWire

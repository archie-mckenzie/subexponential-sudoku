import Sudoku.Digits.MaskCNF.Number
import Sudoku.Digits.MaskCNF.Domain
import Sudoku.Digits.MaskCNF.DomainCount
import Sudoku.Digits.Encoding.EncodingDigits
import Sudoku.SparseCoverCNF

/-! Arithmetically numbered digit clauses on a global placement mask. -/
namespace Sudoku.Frontier.DigitWireMembership

open OAI.Algorithms.SubexponentialSAT DigitWireDomain

def radix (k b : ℕ) (bits : List Bool) (i : ℕ) : ℕ :=
  EncodingSize.digitRadix k (degree b bits i)

def varCount (k b : ℕ) (bits : List Bool) : ℕ :=
  DigitWireMembershipNumber.base k (radix k b bits) (b^4)

def formula (k b : ℕ) (bits : List Bool) : SAT.CNF (Fin (varCount k b bits)) :=
  SparseCoverCNF.rename (DigitWireMembershipNumber.index (N := b^4) k (radix k b bits))
    (Digits.domainFormula k (fun c : Fin (b^4) => degree b bits c.val)
      (fun c i d j => bad b bits c.val i.val d.val j.val))

theorem width_formula (k b : ℕ) (bits : List Bool) :
    SAT.WidthAtMost (max 3 (2*k)) (formula k b bits) :=
  SparseCoverCNF.width_rename _ _ (Digits.width_formula k _ _)

theorem satisfiable_iff_cover (k b : ℕ) (hk : 0 < k) (bits : List Bool)
    (hlen : bits.length = b^6) :
    SAT.Satisfiable (formula k b bits) ↔
      SudokuContainerFormulas.BoundedCover b (FinMaskSelection.decode (b^6) bits) :=
  (SparseCoverCNF.satisfiable_rename_equiv
    (Equiv.ofBijective _ (DigitWireMembershipNumber.index_bijective (N := b^4) k (radix k b bits))) _).trans
    ((Digits.domainFormula_iff k _ _ hk.ne').trans (feasible_iff_cover b bits hlen))

end Sudoku.Frontier.DigitWireMembership

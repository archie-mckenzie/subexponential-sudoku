import Sudoku.Digits.MaskCNF.Formula
import Sudoku.Digits.MaskCNF.Pairs
import Sudoku.Digits.MaskCNF.Rails

/-! Bounded natural-number witnesses for the clauses of a numbered digit
formula. Each witness specifies a counter transition or two padded words. -/

namespace Sudoku.Frontier.DigitWireMembership

open OAI.Algorithms.SubexponentialSAT
open DigitWireMembershipNumber (index sel state)
open DigitWireMembershipRails (codes codeSet)
open DigitWireMembershipPairs (pairCodes)

def railCodes (k b : ℕ) (bits : List Bool) (i g tag : ℕ) : List ℕ :=
  let r := radix k b bits
  codes (r i) (sel k r i g) (state k r i g) tag

def pairConflict (b : ℕ) (bits : List Bool) (i p j q : ℕ) : Prop :=
  DigitWireDomain.degree b bits i ≤ p ∨ DigitWireDomain.degree b bits j ≤ q ∨
    DigitWireDomain.bad b bits i p j q

def RailWitness (k b : ℕ) (bits : List Bool) (P : Finset ℕ → Prop) : Prop :=
  ∃ i < b^4, ∃ g < k, ∃ tag < 2 + 4*radix k b bits i,
    P (railCodes k b bits i g tag).toFinset

def PairWitness (k b : ℕ) (bits : List Bool) (P : Finset ℕ → Prop) : Prop :=
  ∃ i < b^4, ∃ p < (radix k b bits i)^k, ∃ j < b^4, ∃ q < (radix k b bits j)^k,
    pairConflict b bits i p j q ∧ P (pairCodes k (radix k b bits) i p j q).toFinset

end Sudoku.Frontier.DigitWireMembership

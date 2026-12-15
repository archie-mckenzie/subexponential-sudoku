import OAI.Algorithms.SubexponentialSAT.Encoding

/-! Numeric literal codes shared by rail and pair clauses. -/
namespace Sudoku.Frontier.DigitWireMembershipRails

open OAI.Algorithms.SubexponentialSAT

def code {V : Type*} (number : V → ℕ) (l : SAT.Literal V) : ℕ :=
  2 * number l.variable + if l.positive then 1 else 0

def codeSet {V : Type*} [DecidableEq V] (number : V → ℕ) (C : SAT.Clause V) : Finset ℕ :=
  C.image (code number)

theorem code_val {n : ℕ} (l : SAT.Literal (Fin n)) :
    code Fin.val l = Encoding.literalCode l := rfl

end Sudoku.Frontier.DigitWireMembershipRails

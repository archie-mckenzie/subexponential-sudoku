import Sudoku.Digits.MaskCNF.Membership
import Sudoku.Digits.MaskCNF.RailSearch
import Sudoku.Digits.MaskCNF.PairSearch
import Sudoku.Digits.MaskCNF.KeyRange

/-! The serializer's clause filter uses two bounded scans over the physical
mask. Its bound accounts for the entire candidate key range, including keys
that do not denote a canonical sorted clause. -/

namespace Sudoku.Frontier.DigitWireMembershipKeep

open DigitWireLang DigitWireMembership DigitWireClausesOrder
open OAI.Algorithms.SubexponentialSAT

def keep {n : ℕ} (k : ℕ) (b bits key : Expr n) : Expr n :=
  .ifHead (DigitWireMembershipRailSearch.railExistsE k b bits key) (.lit [true])
    (DigitWireMembershipPairSearch.pairExistsE k b bits key)

theorem head_keep_true {n : ℕ} (k : ℕ) (hk : 0 < k) (b bits key : Expr n)
    (v : Fin n → Word)
    (hq : (key.eval v).length < (2 * varCount k (b.eval v).length (bits.eval v)+1)^(max 3 (2*k))) :
    ((keep k b bits key).eval v).headD false = true ↔
      ∃ C ∈ formula k (b.eval v).length (bits.eval v),
        (Encoding.clauseNumbers C).toFinset =
          (decode (2 * varCount k (b.eval v).length (bits.eval v)+1)
            (max 3 (2*k)) (key.eval v).length).toFinset := by
  let V := varCount k (b.eval v).length (bits.eval v)
  let target := decode (2*V+1) (max 3 (2*k)) (key.eval v).length
  let P := fun S : Finset ℕ => ∀ a < 2*V, a∈S ↔ a∈target
  have hor : ((keep k b bits key).eval v).headD false = true ↔
      ((DigitWireMembershipRailSearch.railExistsE k b bits key).eval v).headD false = true ∨
      ((DigitWireMembershipPairSearch.pairExistsE k b bits key).eval v).headD false = true := by
    cases h : ((DigitWireMembershipRailSearch.railExistsE k b bits key).eval v).headD false <;>
      simp [keep, Expr.eval, h, -List.headD_eq_head?_getD]
  rw [hor,DigitWireMembershipRailSearch.head_railExistsE_true k hk,
    DigitWireMembershipPairSearch.head_pairExistsE_true k hk]
  change RailWitness k (b.eval v).length (bits.eval v) P ∨
    PairWitness k (b.eval v).length (bits.eval v) P ↔ _
  rw [witness_iff]
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  exact bounded_match_iff hq C

end Sudoku.Frontier.DigitWireMembershipKeep

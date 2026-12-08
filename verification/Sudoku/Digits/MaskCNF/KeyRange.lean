import Sudoku.Digits.Wire.ClausesOrder

/-! Comparing literal-code sets on the full numbered alphabet is sufficient
even when the candidate key is not a valid canonical clause. -/
namespace Sudoku.Frontier.DigitWireMembershipKeep

open DigitWireClausesOrder OAI.Algorithms.SubexponentialSAT

theorem decoded_lt {B w q a : ℕ} (hB : 0 < B) (hq : q < B^w) (ha : a ∈ decode B w q) :
    a+1 < B := by
  induction w generalizing q with
  | zero => simp [decode] at ha
  | succ w ih =>
    have hd : q / B^w < B := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hB _)).mpr
      simpa [pow_succ,Nat.mul_comm] using hq
    cases h : q / B^w with
    | zero => simp [decode,h] at ha
    | succ x =>
      simp only [decode,h,List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact ih (Nat.mod_lt _ (pow_pos hB _)) ha

theorem bounded_match_iff {V w q : ℕ} (hq : q < (2*V+1)^w) (C : SAT.Clause (Fin V)) :
    (∀ a < 2*V, a ∈ (Encoding.clauseNumbers C).toFinset ↔ a ∈ decode (2*V+1) w q) ↔
    (Encoding.clauseNumbers C).toFinset = (decode (2*V+1) w q).toFinset := by
  constructor
  · intro hb
    ext a
    simp only [List.mem_toFinset]
    by_cases ha : a < 2*V
    · simpa only [List.mem_toFinset] using hb a ha
    · constructor
      · intro hm
        exact (ha (Encoding.mem_clauseNumbers_lt hm)).elim
      · intro hm
        have hl := decoded_lt (B := 2*V+1) (by omega) hq hm
        omega
  · intro hs a _
    rw [hs]
    simp

end Sudoku.Frontier.DigitWireMembershipKeep

import Sudoku.DecisionPreprocessingRuntime

/-! Polynomial preparation costs as functions of the board's block side. -/
namespace Sudoku.Frontier.RawBudget

def BoardPolynomial (f : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ b, f b ≤ C * (b + 1) ^ d

namespace BoardPolynomial

variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : BoardPolynomial (fun _ => c) := ⟨c, 0, by simp⟩

theorem id : BoardPolynomial (fun b => b) := ⟨1, 1, by simp⟩

theorem mono (hg : BoardPolynomial g) (hle : ∀ b, f b ≤ g b) : BoardPolynomial f := by
  obtain ⟨C, d, h⟩ := hg
  exact ⟨C, d, fun b => (hle b).trans (h b)⟩

theorem add (hf : BoardPolynomial f) (hg : BoardPolynomial g) :
    BoardPolynomial (fun b => f b + g b) := by
  obtain ⟨C, d, hC⟩ := hf
  obtain ⟨D, e, hD⟩ := hg
  refine ⟨C + D, max d e, fun b => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hC b).trans <| Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (Nat.succ_pos b) (le_max_left d e))
    ((hD b).trans <| Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (Nat.succ_pos b) (le_max_right d e))

theorem mul (hf : BoardPolynomial f) (hg : BoardPolynomial g) :
    BoardPolynomial (fun b => f b * g b) := by
  obtain ⟨C, d, hC⟩ := hf
  obtain ⟨D, e, hD⟩ := hg
  refine ⟨C * D, d + e, fun b => (Nat.mul_le_mul (hC b) (hD b)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem pow (hf : BoardPolynomial f) (k : ℕ) : BoardPolynomial (fun b => (f b) ^ k) := by
  obtain ⟨C, d, hC⟩ := hf
  refine ⟨C^k, d*k, fun b => (Nat.pow_le_pow_left (hC b) k).trans_eq ?_⟩
  rw [mul_pow, pow_mul]

theorem requirementCount : BoardPolynomial DecisionPreprocessingRuntime.requirementCount :=
  (const 4).mul (id.pow 4)

theorem maskLength : BoardPolynomial DecisionPreprocessingRuntime.maskLength :=
  (const 1).add ((((const 8).mul (id.pow 4)).add (const 2)).mul (id.pow 6))

theorem weightLength : BoardPolynomial DecisionPreprocessingRuntime.weightLength :=
  (((((const 8).mul (id.pow 4)).add ((const 2).mul (id.pow 6))).add (const 4)).mul (id.pow 6))

/-- Substitute the universe size and its maximum admissible header length into
a fixed polynomial bound for the preparation command. -/
theorem parameter {time : ℕ → ℕ → ℕ} {C d : ℕ}
    (h : ∀ n L, L ≤ n+1 → time n L ≤ C * (n+L+2)^d) :
    BoardPolynomial (fun b => time (4*b^4) (4*b^4+1)) :=
  ((const C).mul (((requirementCount.add (requirementCount.add (const 1))).add
    (const 2)).pow d)).mono (fun b => h (4*b^4) (4*b^4+1) le_rfl)

end BoardPolynomial

def headerCap (C e b : ℕ) : ℕ :=
  C * (4*b^4 + (4*b^4 + 1) + 16)^e

theorem boardPolynomial_at_header (C e : ℕ) : BoardPolynomial (headerCap C e) :=
  (BoardPolynomial.const C).mul (((BoardPolynomial.requirementCount.add
    (BoardPolynomial.requirementCount.add (BoardPolynomial.const 1))).add
    (BoardPolynomial.const 16)).pow e)

theorem header_cap_le {f : ℕ → ℕ → ℕ} {C e : ℕ}
    (hT : ∀ n L, f n L ≤ C * (n + L + 16)^e)
    (b L : ℕ) (hL : L ≤ 4*b^4 + 1) : f (4*b^4) L ≤ headerCap C e b :=
  (hT _ _).trans <| Nat.mul_le_mul_left C <| Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_left hL _) _) e

end Sudoku.Frontier.RawBudget

import Sudoku.Digits.Containers.ParameterStage
import Sudoku.Digits.Containers.Unary
import Sudoku.Digits.Containers.Polynomial

/-! Uniform timing over all padded encodings of the same universe size. The
finite maximum is a proof bound. The program reads its actual header. -/
namespace Sudoku.Frontier.RawHeader

open RawBudget DecisionPreprocessingRuntime

def maxTime (T : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (Finset.range (requirementCount b + 2)).sup (T (requirementCount b))

def unaryTime (T : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let n := requirementCount b
  RawUnary.timeBound (fun _ _ => maxTime T b) n (n + 1)

def stageTime (T : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let n := requirementCount b
  RawParameterStage.bound (fun _ _ => unaryTime T b) n (n + 1)

def storage (T : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  requirementCount b + 1 + unaryTime T b

theorem padded (T : ℕ → ℕ → ℕ) (b L : ℕ) (hL : L ≤ requirementCount b + 1) :
    RawParameterStage.bound (RawUnary.timeBound T) (requirementCount b) L ≤ stageTime T b ∧
    L + RawUnary.timeBound T (requirementCount b) L ≤ storage T b := by
  have hT : T (requirementCount b) L ≤ maxTime T b :=
    Finset.le_sup (Finset.mem_range.mpr (by omega : L < requirementCount b + 2))
  have hU : RawUnary.timeBound T (requirementCount b) L ≤ unaryTime T b := by
    unfold RawUnary.timeBound unaryTime
    change T _ L + 128 * (6 * requirementCount b + 6) * (L + T _ L + 1) + 2 ≤
      maxTime T b + 128 * (6 * requirementCount b + 6) *
        (requirementCount b + 1 + maxTime T b + 1) + 2
    gcongr
  exact ⟨Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add hL hU) 10),
    Nat.add_le_add hL hU⟩

theorem maxTime_poly (T : ℕ → ℕ → ℕ)
    (h : ∃ C d : ℕ, ∀ n L, T n L ≤ C * (n+L+16)^d) :
    BoardPolynomial (maxTime T) := by
  obtain ⟨C,d,h⟩ := h
  apply (boardPolynomial_at_header C d).mono
  intro b
  apply Finset.sup_le
  intro L hL
  have leL := Finset.mem_range.mp hL
  exact header_cap_le h b L (by change L ≤ requirementCount b + 1; omega)

theorem polynomial (T : ℕ → ℕ → ℕ)
    (h : ∃ C d : ℕ, ∀ n L, T n L ≤ C * (n+L+16)^d) :
    BoardPolynomial (stageTime T) ∧ BoardPolynomial (storage T) := by
  have n := BoardPolynomial.requirementCount
  have t := maxTime_poly T h
  have L := n.add (.const 1)
  have U : BoardPolynomial (unaryTime T) :=
    (t.add (((BoardPolynomial.const 128).mul (((BoardPolynomial.const 6).mul n).add (.const 6))).mul
      ((L.add t).add (.const 1)))).add (.const 2)
  exact ⟨(BoardPolynomial.const 32).mul ((L.add U).add (.const 10)), L.add U⟩

end Sudoku.Frontier.RawHeader

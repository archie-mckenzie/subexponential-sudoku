import Sudoku.CanonicalCover
import Sudoku.SudokuInputIndices

/-! An additive canonical objective first minimizes cover size, then counts
placements outside the supplied parents, then orders the remaining ties by
the binary characteristic vector in arithmetic candidate order. -/
namespace Sudoku.Frontier.PackedExceptionWeight

open Finset CanonicalCover

variable {b : ℕ}

def outside (f g : Completion b) (a : Candidate b) : Bool :=
  decide (a.2 ≠ f a.1 ∧ a.2 ≠ g a.1)

def penalty (f g : Completion b) (s : Finset (Candidate b)) : ℕ :=
  (s.filter (fun a => outside f g a)).card

def weight (f g : Completion b) (a : Candidate b) : ℕ :=
  ((b^6+1) + (if outside f g a then 1 else 0)) * 2^(b^6) +
    2^(InputIndices.candidateEquiv b a).val

private def code (s : Finset (Candidate b)) : ℕ :=
  CanonicalWeights.binaryCode (s.image (InputIndices.candidateEquiv b))

private theorem code_eq (s : Finset (Candidate b)) :
    code s = ∑ a ∈ s, 2^(InputIndices.candidateEquiv b a).val := by
  unfold code CanonicalWeights.binaryCode
  rw [sum_image]
  exact fun _ _ _ _ h => (InputIndices.candidateEquiv b).injective h

private theorem code_lt (s : Finset (Candidate b)) : code s < 2^(b^6) :=
  CanonicalWeights.binaryCode_lt _

private theorem code_injective : Function.Injective (@code b) := fun _ _ h =>
  image_injective (InputIndices.candidateEquiv b).injective
    (CanonicalWeights.binaryCode_injective h)

private theorem size_le (s : Finset (Candidate b)) : s.card ≤ b^6 := by
  calc
    s.card ≤ Fintype.card (Candidate b) := card_le_univ _
    _ = b ^ 6 := (Fintype.card_congr (InputIndices.candidateEquiv b)).trans (Fintype.card_fin _)

private theorem penalty_le_size (f g : Completion b) (s : Finset (Candidate b)) :
    penalty f g s ≤ b^6 := (card_filter_le ..).trans (size_le s)

private theorem expansion (f g : Completion b) (s : Finset (Candidate b)) :
    cost (weight f g) s = (s.card * (b^6+1) + penalty f g s) * 2^(b^6) + code s := by
  unfold cost weight penalty
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, code_eq, sum_const, smul_eq_mul]
  simp only [Finset.card_filter]

private theorem upper_digit {a d x y r : ℕ} (hy : y < r)
    (h : a*r+x ≤ d*r+y) : a ≤ d := by
  by_contra! hn
  have ha := Nat.mul_le_mul_right r (show d+1 ≤ a by omega)
  rw [Nat.add_mul,one_mul] at ha
  omega

theorem card_le (f g : Completion b) {s t : Finset (Candidate b)}
    (h : cost (weight f g) s ≤ cost (weight f g) t) : s.card ≤ t.card := by
  rw [expansion,expansion] at h
  exact upper_digit (Nat.lt_succ_of_le (penalty_le_size f g t)) (upper_digit (code_lt t) h)

theorem penalty_le (f g : Completion b) {s t : Finset (Candidate b)}
    (hc : s.card = t.card) (h : cost (weight f g) s ≤ cost (weight f g) t) :
    penalty f g s ≤ penalty f g t := by
  rw [expansion,expansion,hc] at h
  exact Nat.le_of_add_le_add_left (upper_digit (code_lt t) h)

theorem separates (f g : Completion b) (allowed : Finset (Candidate b)) :
    Separates allowed (weight f g) := by
  intro s _ t _ he
  have hc := le_antisymm (card_le f g he.le) (card_le f g he.ge)
  have hp := le_antisymm (penalty_le f g hc he.le) (penalty_le f g hc.symm he.ge)
  apply code_injective
  rwa [expansion,expansion,hc,hp,Nat.add_left_cancel_iff] at he

/-- The whole objective fits in at most 3 b⁶ + 2 binary digits, even when
the candidate subfamily contains every placement on the board. -/
theorem cost_lt_pow (f g : Completion b) (s : Finset (Candidate b)) :
    cost (weight f g) s < 2^(3*b^6+2) := by
  let m := b^6
  have hc : s.card ≤ m := size_le _
  have hp : penalty f g s ≤ m := penalty_le_size _ _ _
  have sum_lt : (s.card*(m+1)+penalty f g s)+1 ≤ (m+1)^2 := by
    have a := Nat.mul_le_mul_right (m+1) hc
    nlinarith
  have hm : m+1 ≤ 2^(m+1) := (Nat.lt_two_pow_self (n := m+1)).le
  have bound : (m+1)^2 ≤ (2^(m+1))^2 := Nat.pow_le_pow_left hm 2
  rw [expansion]
  calc
    _ < (s.card*(m+1)+penalty f g s+1)*2^m := by
      rw [Nat.add_mul (s.card*(m+1)+penalty f g s) 1,one_mul]
      exact Nat.add_lt_add_left (code_lt _) _
    _ ≤ (2^(m+1))^2*2^m := Nat.mul_le_mul_right _ (sum_lt.trans bound)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; dsimp [m]; ring

end Sudoku.Frontier.PackedExceptionWeight

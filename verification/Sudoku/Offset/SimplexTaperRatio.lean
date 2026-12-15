import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! A finite doubling estimate for a simplex and its outer layers. -/

namespace Sudoku.Frontier.SimplexTaperRatio

/-- Number of monomials in h variables of total degree at most S. -/
def mass (h S : ℕ) : ℕ := (S+h).choose h

theorem mono (h : ℕ) {t u : ℕ} (le : t ≤ u) : mass h t ≤ mass h u :=
  Nat.choose_le_choose _ (Nat.add_le_add_right le _)

/-- The next layer, measured against the preceding simplex. -/
theorem layer (h t : ℕ) :
    (mass h (t+1) - mass h t) * (t+1) = mass h t * h := by
  have e := Nat.choose_mul_succ_eq (t+h) h
  rw [show t+h+1-h = t+1 by omega, show t+h+1 = t+1+h by omega] at e
  unfold mass
  rw [Nat.sub_mul, ← e, Nat.mul_add, Nat.add_sub_cancel_left]

/-- The same layer measured against the larger simplex. -/
theorem outer (h t : ℕ) :
    (mass h (t+1) - mass h t) * (t+1+h) = mass h (t+1) * h := by
  rw [Nat.mul_add, layer, ← Nat.add_mul, Nat.add_sub_of_le (mono h (by omega))]

/-- Up to degree S each additional layer contributes at least h/S
times the mass present at the start of the interval. -/
theorem gain (h t m S : ℕ) (fit : t+m ≤ S) :
    m * h * mass h t ≤ (mass h (t+m) - mass h t) * S := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prior := ih (by omega)
    have inc : h * mass h t ≤ (mass h (t+m+1) - mass h (t+m)) * S := by
      calc
        _ ≤ mass h (t+m) * h := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (mono h (by omega))
        _ = _ := (layer h (t+m)).symm
        _ ≤ _ := Nat.mul_le_mul_left _ fit
    have eq : mass h (t+m+1) - mass h t =
        mass h (t+m) - mass h t + (mass h (t+m+1) - mass h (t+m)) := by
      have := mono h (show t ≤ t+m by omega)
      have := mono h (show t+m ≤ t+m+1 by omega)
      omega
    rw [← Nat.add_assoc, eq, Nat.succ_mul, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add prior inc

/-- Blocks of m layers double the mass until degree S. -/
theorem blocks {h S m q t : ℕ} (pos : 0 < S) (den : S ≤ m*h)
    (fit : t + q*m ≤ S) : 2^q * mass h t ≤ mass h (t+q*m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at fit ⊢
    let u := t+q*m
    have step : mass h u ≤ mass h (u+m) - mass h u := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [Nat.mul_comm S (_ - _)]
      exact (Nat.mul_le_mul_right _ den).trans (gain h u m S fit)
    rw [pow_succ', Nat.mul_assoc]
    refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans ?_
    change 2 * mass h u ≤ mass h (u+m)
    omega

/-- If q blocks fit before the cap, every slab above the cap
and the adjacent layer have small combined mass. -/
theorem estimates {h S J q m : ℕ} (hh : 2 ≤ h) (hS : J ≤ S) (hJ : 1 ≤ J)
    (hlarge : 2*J ≤ S+h) (den : S ≤ m*h) (steps : q*m ≤ J-1) (expo : h^2 ≤ 2^q) :
    h*2*mass h (S-J) ≤ mass h S ∧
    h^2*mass h (S-(J-1)) ≤ mass h S ∧
    h^2*(mass h (S-(J-1)) - mass h (S-J))*(S+h) ≤ 2*h*mass h S := by
  have fit : S-(J-1)+q*m ≤ S := by omega
  have bulk : h^2*mass h (S-(J-1)) ≤ mass h S := by
    exact (Nat.mul_le_mul_right _ expo).trans
      ((blocks (by omega) den fit).trans (mono h fit))
  refine ⟨(Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul_left h hh)
    (mono h (by omega))).trans bulk, bulk, ?_⟩
  rw [show S-(J-1) = S-J+1 by omega] at bulk ⊢
  calc
    _ ≤ h^2*(mass h (S-J+1) - mass h (S-J))*(2*(S-J+1+h)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = h^2 * ((mass h (S-J+1) - mass h (S-J)) * (S-J+1+h)) * 2 := by ring
    _ = 2*h*(h^2*mass h (S-J+1)) := by rw [outer]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ bulk

/-- A choice of truncation matching the layer estimates and avoiding
any real-number estimates of the binomial coefficients. -/
theorem parameters {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : 2*q ≤ J) :
    let m := (J-1)/q
    let S := m*h
    J ≤ S ∧ 2*J ≤ S+h ∧ q*m ≤ J-1 ∧ J*h ≤ q*(S+h) ∧ S ≤ J*h := by
  let m := (J-1)/q
  have upper : q*m ≤ J-1 := Nat.mul_div_le _ _
  have low : J-1 < q*(m+1) := Nat.lt_mul_div_succ (J-1) hq
  rw [Nat.mul_add, Nat.mul_one] at low
  have le : 2*(q*m) ≤ m*h := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2*q)]
    exact Nat.mul_le_mul_left _ hh
  refine ⟨show J ≤ m*h by omega, show 2*J ≤ m*h+h by omega, upper, ?_, ?_⟩
  · calc
      J*h ≤ (q*m + q)*h := Nat.mul_le_mul_right _ (by omega)
      _ = q*(m*h+h) := by ring
  · exact Nat.mul_le_mul_right _ ((Nat.div_le_self (J-1) q).trans (Nat.sub_le _ _))

end Sudoku.Frontier.SimplexTaperRatio

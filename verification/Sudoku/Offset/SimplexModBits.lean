import Sudoku.Offset.SimplexModulus

/-! Residue arithmetic with a composite modulus. Intermediates in
addition and subtraction have at most one extra bit. Multiplication
scans a bounded number of low bits by halving and uses two reduced
additions for each bit. Charges count the widths of comparisons,
shifts, additions and subtractions. -/

namespace Sudoku.Frontier.SimplexModBits

variable {m B : ℕ}

noncomputable def value (a : Fin m) : ZMod m := a.val

def plus (a b : Fin m) : Fin m :=
  if h : a.val + b.val < m then ⟨a.val+b.val,h⟩ else ⟨a.val+b.val-m, by omega⟩

def minus (a b : Fin m) : Fin m :=
  if h : a.val < b.val then ⟨a.val+m-b.val, by omega⟩ else ⟨a.val-b.val, by omega⟩

theorem value_plus (a b : Fin m) : value (plus a b) = value a + value b := by
  unfold value plus
  split_ifs with h
  · simp
  · rw [Nat.cast_sub (by omega : m ≤ a.val + b.val)]
    simp

theorem value_minus (a b : Fin m) : value (minus a b) = value a - value b := by
  unfold value minus
  split_ifs with h
  · rw [Nat.cast_sub (by omega : b.val ≤ a.val + m)]
    simp
  · exact Nat.cast_sub (by omega : b.val ≤ a.val)

theorem width (hm : m < 2^B) (a b : Fin m) :
    a.val + b.val < 2^(B+1) ∧ a.val + m < 2^(B+1) := by
  rw [pow_succ]
  omega

/-- Scan the low bits, starting with any leading zeros. Each step
uses two reduced additions, one shift, and a bit test. -/
def scan (B : ℕ) (a : Fin m) : ℕ → ℕ → Fin m × ℕ
  | 0, _ => (⟨0, Nat.zero_lt_of_lt a.isLt⟩, 0)
  | k+1, y =>
    let r := scan B a k (y/2)
    let bit := if y%2 = 0 then (⟨0, Nat.zero_lt_of_lt a.isLt⟩ : Fin m) else a
    (plus (plus r.1 r.1) bit, r.2 + 8*(B+1))

theorem scan_eq (B : ℕ) (a : Fin m) (k y : ℕ) (hy : y < 2^k) :
    value (scan B a k y).1 = value a * y ∧ (scan B a k y).2 = k * (8*(B+1)) := by
  induction k generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    simp [this,scan,value]
  | succ k ih =>
    rw [pow_succ] at hy
    obtain ⟨eq,work⟩ := ih (y/2) (by omega)
    rw [scan]
    dsimp only
    rw [work, Nat.succ_mul k, value_plus, value_plus, eq]
    refine ⟨?_,rfl⟩
    by_cases e : y%2 = 0
    · rw [ite_eq_left e]
      have t : (y : ZMod m) = ((y/2 : ℕ) : ZMod m) + ((y/2 : ℕ) : ZMod m) := by
        simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod m))
          (show y = y/2 + y/2 by omega)
      rw [t]
      simp [value,mul_add]
    · rw [ite_eq_right e]
      have t : (y : ZMod m) = ((y/2 : ℕ) : ZMod m) + ((y/2 : ℕ) : ZMod m) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod m))
          (show y = y/2 + y/2 + 1 by omega)
      rw [t]
      ring

def times (B : ℕ) (a b : Fin m) := scan B a B b.val

theorem times_eq (hm : m < 2^B) (a b : Fin m) :
    value (times B a b).1 = value a * value b ∧
      (times B a b).2 ≤ 8*(B+1)^2 := by
  obtain ⟨eq,cost⟩ := scan_eq B a B b.val (lt_trans b.isLt hm)
  exact ⟨eq,cost.le.trans (by nlinarith)⟩

end Sudoku.Frontier.SimplexModBits

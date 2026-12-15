import Sudoku.Digits.Wire.ClausesOrder

/-! A left-to-right check of increasing digits followed by zero padding.
It characterizes the integer keys of strictly increasing literal-code lists. -/

namespace Sudoku.Frontier.DigitWireClausesGuard

open DigitWireClausesOrder

def validAfter (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, q, _ => decide (q = 0)
  | w+1, q, p =>
    let d := q / B ^ w
    if d = 0 then decide (q = 0)
    else decide (p < d) && validAfter B w (q % B ^ w) d

theorem sound {B w q p : ℕ} (hv : validAfter B w q p = true) :
    key B w (decode B w q) = q ∧ (decode B w q).Pairwise (· < ·) ∧
    ∀ x ∈ decode B w q, p < x+1 := by
  induction w generalizing q p with
  | zero => simpa [validAfter, key, decode, eq_comm] using hv
  | succ w ih =>
    cases hd : q / B^w with
    | zero =>
      have hq : q = 0 := by simpa [validAfter, hd] using hv
      subst q
      simp [key, decode]
    | succ d =>
      have h : p < d+1 ∧ validAfter B w (q % B^w) (d+1) = true := by
        simpa [validAfter, hd] using hv
      obtain ⟨hr, hs, ha⟩ := ih h.2
      simp only [decode, hd, key, List.pairwise_cons, List.mem_cons]
      refine ⟨?_, ⟨fun x hx => by have := ha x hx; omega, hs⟩, ?_⟩
      · rw [hr, ← hd]
        exact Nat.div_add_mod' q (B^w)
      · intro x hx
        rcases hx with rfl | hx
        · exact h.1
        · exact h.1.trans (ha x hx)

theorem valid_key {B : ℕ} (hB : 0 < B) (w : ℕ) (xs : List ℕ) (p : ℕ)
    (hw : xs.length ≤ w) (hb : ∀ x ∈ xs, x+1 < B)
    (hs : xs.Pairwise (· < ·)) (hp : ∀ x ∈ xs, p < x+1) :
    validAfter B w (key B w xs) p = true := by
  induction w generalizing xs p with
  | zero => simp [key, validAfter]
  | succ w ih =>
    cases xs with
    | nil => simp [key, validAfter]
    | cons x xs =>
      let r := key B w xs
      have hb' : ∀ y ∈ xs, y+1 < B := fun y hy => hb y (List.mem_cons_of_mem _ hy)
      have hr : r < B ^ w := key_lt hB w xs hb'
      have hd : ((x+1)*B^w + r) / B^w = x+1 := by
        rw [Nat.mul_comm (x+1), Nat.mul_add_div (pow_pos hB _), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm : ((x+1)*B^w + r) % B^w = r := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
      have hx := hp x List.mem_cons_self
      obtain ⟨hx', hs'⟩ := List.pairwise_cons.mp hs
      have hnext := ih xs (x+1) (by simpa using hw) hb' hs'
        (fun y hy => Nat.succ_lt_succ (hx' y hy))
      change validAfter B (w+1) ((x+1)*B^w + r) p = true
      simp [validAfter, hd, hm, hx, hnext, r]

theorem decode_mem_iff_digit_key {B w q p : ℕ} (h : validAfter B w q p = true) :
    key B w (decode B w q) = q := (sound h).1

end Sudoku.Frontier.DigitWireClausesGuard

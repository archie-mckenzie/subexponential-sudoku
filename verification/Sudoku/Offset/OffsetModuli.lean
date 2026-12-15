import Sudoku.Offset.SimplexModulus

/-! A collection of small composite moduli. Consecutive finite differences
show that any common positive multiple exceeds the number of completions.
No primality assumption or prime enumeration enters this test. -/
namespace Sudoku.Frontier.OffsetModuli
open Finset

private def entry (d j : ℕ) := 1 + d * (j+1)
private def block (d j t : ℕ) := ∏ k ∈ range t, entry d (j+k)

private theorem back (d j t : ℕ) :
    block d j (t+1) = block d j t * entry d (j+t) :=
  prod_range_succ _ _

private theorem front (d j t : ℕ) :
    block d j (t+1) = block d (j+1) t * entry d j := by
  unfold block
  rw [prod_range_succ']
  simp only [Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show j + (i+1) = j+1+i by omega]

private theorem difference (d n j t : ℕ)
    (h : ∀ k ≤ t, entry d (j+k) ∣ n) :
    block d j (t+1) ∣ n * t.factorial * d^t := by
  induction t generalizing j with
  | zero => simpa [back,block] using h 0 (by decide)
  | succ t ih =>
    have l := ih j (fun k hk => h k (by omega))
    have r := ih (j+1) (fun k hk => by
      rw [show j+1+k = j+(k+1) by omega]
      exact h _ (by omega))
    have a : block d j (t+1+1) ∣ n*t.factorial*d^t*entry d (j+(t+1)) := by
      rw [back]
      exact mul_dvd_mul l dvd_rfl
    have b : block d j (t+1+1) ∣ n*t.factorial*d^t*entry d j := by
      rw [front]
      exact mul_dvd_mul r dvd_rfl
    have e := Nat.dvd_sub a b
    rw [← Nat.mul_sub_left_distrib,
      show entry d (j+(t+1)) - entry d j = d*(t+1) by
        unfold entry
        rw [show j+(t+1)+1 = j+1+(t+1) by omega,Nat.mul_add,← Nat.add_assoc,Nat.add_sub_cancel_left]]
      at e
    rw [Nat.factorial_succ,pow_succ]
    exact e.trans (dvd_of_eq (by ring))

private theorem cop (d t : ℕ) : Nat.Coprime (block d 0 t) d := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    rw [back]
    exact ih.mul_left ((Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)).symm

private theorem lower (d t : ℕ) :
    d^t * t.factorial ≤ block d 0 t := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    rw [back,pow_succ,Nat.factorial_succ,Nat.zero_add]
    calc
      _ = d^t * t.factorial * (d * (t+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (Nat.le_add_left _ _)

theorem progression (d n t : ℕ) (hn : 0 < n)
    (h : ∀ j ≤ t, 1 + d*(j+1) ∣ n) : d^(t+1) ≤ n := by
  have hd := difference d n 0 t (by simpa [entry])
  have hm : block d 0 (t+1) ∣ n*t.factorial :=
    ((cop d (t+1)).pow_right t).dvd_of_dvd_mul_right hd
  have hl := (lower d (t+1)).trans (Nat.le_of_dvd (Nat.mul_pos hn (Nat.factorial_pos _)) hm)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_succ _))).trans hl)
    (Nat.factorial_pos _)

/-- The test uses b⁶+1 moduli, each with just one large factor u!. -/
def modulus (u j : ℕ) := 1 + 2 * u.factorial * (j+1)

theorem unit (u j : ℕ) : IsUnit ((u.factorial : ℕ) : ZMod (modulus u j)) := by
  rw [ZMod.isUnit_iff_coprime, modulus, Nat.mul_comm 2, Nat.mul_assoc,
    Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

theorem detect (u b n : ℕ) (hn : n ≤ 2^(b^6)) :
    n ≠ 0 ↔ ∃ j : Fin (b^6+1), (n : ZMod (modulus u j.val)) ≠ 0 := by
  constructor
  · intro nz
    by_contra! h
    have lo : 2 ≤ 2 * u.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    have up := progression (2*u.factorial) n (b^6) (Nat.pos_of_ne_zero nz)
      (fun j hj => (ZMod.natCast_eq_zero_iff n (modulus u j)).mp (h ⟨j,Nat.lt_succ_of_le hj⟩))
    exact (Nat.pow_lt_pow_right (show 1 < (2:ℕ) by decide) (Nat.lt_succ_self (b^6))).not_ge
      ((Nat.pow_le_pow_left lo _).trans (up.trans hn))
  · rintro ⟨j,h⟩ eq
    simp [eq] at h

theorem completion_bound {b : ℕ} (S : Finset (Completion b)) :
    S.card ≤ 2^(b^6) := by
  refine S.card_le_univ.trans ?_
  change Fintype.card (Cell b → Coord b) ≤ _
  rw [Fintype.card_fun,card_cell,card_coord,show b^6 = b^2 * b^4 by ring,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _


theorem factorial_bound {u b : ℕ} (hu : u ≤ b) : u.factorial ≤ 2^(b^3) := by
  calc
    u.factorial ≤ u^u := Nat.factorial_le_pow _
    _ ≤ (2^u)^u := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.mul_le_mul hu hu).trans (by cases b with
        | zero => decide
        | succ b => rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))

theorem modulus_bound {u b : ℕ} (hu : u ≤ b) (j : Fin (b^6+1)) :
    modulus u j.val ≤ 1 + 2 * 2^(b^3) * (b^6+1) :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (factorial_bound hu)) j.isLt) _

end Sudoku.Frontier.OffsetModuli

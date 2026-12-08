import Mathlib.Analysis.SpecialFunctions.Exp

/-! Runtime envelopes for fixed programs, with constants uniform over board sizes. -/
namespace Sudoku.Frontier.DigitBatchRate

open Filter

/-- A polynomial prefactor and a constant multiple of the chosen exponent. -/
def Majorized (G f : ℕ → ℝ) : Prop :=
  ∃ C A : ℝ, ∃ d : ℕ, 0 < C ∧ 0 < A ∧
    ∀ᶠ b in atTop, f b ≤ C * ((b : ℝ) + 1)^d * Real.exp (A * G b)

namespace Majorized

variable {G f g : ℕ → ℝ}

theorem mono (hg : Majorized G g) (hle : ∀ᶠ b in atTop, f b ≤ g b) : Majorized G f := by
  obtain ⟨C,A,d,hC,hA,hg⟩ := hg
  exact ⟨C,A,d,hC,hA,hle.and hg |>.mono fun _ h => h.1.trans h.2⟩

theorem polynomial {C : ℝ} {d : ℕ} (hG : ∀ᶠ b in atTop, 0 ≤ G b)
    (hC : 0 < C) (hf : ∀ᶠ b in atTop, f b ≤ C * ((b : ℝ) + 1)^d) : Majorized G f := by
  refine ⟨C,1,d,hC,zero_lt_one,?_⟩
  filter_upwards [hG,hf] with b hb h
  exact h.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by simpa using hb)))

theorem const (hG : ∀ᶠ b in atTop, 0 ≤ G b) (c : ℝ) : Majorized G (fun _ => c) := by
  apply polynomial (C := max c 1) (d := 0) hG (lt_of_lt_of_le zero_lt_one (le_max_right ..))
  exact Eventually.of_forall fun _ => by simp

private theorem factor_mono {b d e : ℕ} {A B y : ℝ}
    (hd : d ≤ e) (hA : A ≤ B) (hy : 0 ≤ y) :
    ((b : ℝ)+1)^d * Real.exp (A*y) ≤ ((b : ℝ)+1)^e * Real.exp (B*y) := by
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hd)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA hy)) (Real.exp_pos _).le (by positivity)

theorem add (hf : Majorized G f) (hg : Majorized G g) (hG : ∀ᶠ b in atTop, 0 ≤ G b) :
    Majorized G (fun b => f b + g b) := by
  obtain ⟨C,A,d,hC,hA,ha⟩ := hf
  obtain ⟨D,B,e,hD,hB,hb⟩ := hg
  refine ⟨C+D,A+B,d+e,add_pos hC hD,add_pos hA hB,?_⟩
  filter_upwards [hG,ha,hb] with b hy h₁ h₂
  have h₃ := factor_mono (b := b) (A := A) (Nat.le_add_right d e) (le_add_of_nonneg_right hB.le) hy
  have h₄ := factor_mono (b := b) (A := B) (Nat.le_add_left e d) (le_add_of_nonneg_left hA.le) hy
  rw [mul_assoc] at h₁ h₂ ⊢
  rw [add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₃ hC.le))
    (h₂.trans (mul_le_mul_of_nonneg_left h₄ hD.le))

theorem mul (hf : Majorized G f) (hg : Majorized G g) (hg₀ : ∀ᶠ b in atTop, 0 ≤ g b) :
    Majorized G (fun b => f b * g b) := by
  obtain ⟨C,A,d,hC,hA,ha⟩ := hf
  obtain ⟨D,B,e,hD,hB,hb⟩ := hg
  refine ⟨C*D,A+B,d+e,mul_pos hC hD,add_pos hA hB,?_⟩
  filter_upwards [ha,hb,hg₀] with b h₁ h₂ hg'
  have h := mul_le_mul h₁ h₂ hg' (by positivity)
  rw [pow_add, add_mul, Real.exp_add]
  exact h.trans_eq (by ring)

theorem const_mul (hf : Majorized G f) {K : ℝ} (hK : 0 < K) : Majorized G (fun b => K * f b) := by
  obtain ⟨C,A,d,hC,hA,hf⟩ := hf
  refine ⟨K*C,A,d,mul_pos hK hC,hA,?_⟩
  filter_upwards [hf] with b hb
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hK.le

theorem envelope {C A : ℝ} (d : ℕ) (hC : 0 < C) (hA : 0 < A) :
    Majorized G (fun b => C*((b : ℝ)+1)^d * Real.exp (A*G b)) :=
  ⟨C,A,d,hC,hA,Eventually.of_forall fun _ => le_rfl⟩

/-- Loosen an envelope that allows a zero coefficient or exponent. -/
theorem of_nonneg_envelope (hG : ∀ᶠ b in atTop, 0 ≤ G b) {C A : ℝ} {d : ℕ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hf : ∀ᶠ b in atTop,
      f b ≤ C*((b : ℝ)+1)^d * Real.exp (A*G b)) : Majorized G f := by
  refine ⟨C+1,A+1,d,by linarith,by linarith,?_⟩
  filter_upwards [hG,hf] with b hg hb
  apply hb.trans
  gcongr <;> linarith

theorem of_nat_polynomial {t : ℕ → ℕ} (hG : ∀ᶠ b in atTop, 0 ≤ G b)
    (ht : ∃ c d : ℕ, ∀ b, t b ≤ c * (b+1)^d) : Majorized G (fun b => (t b : ℝ)) := by
  obtain ⟨c,d,h⟩ := ht
  apply polynomial (C := (c:ℝ)+1) (d := d) hG (by positivity)
  apply Eventually.of_forall
  intro b
  have hb : (t b : ℝ) ≤ (c:ℝ) * ((b:ℝ)+1)^d := by exact_mod_cast h b
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Copying the outer input is charged once. Encoding, per-mask metadata and SAT
execution may each be repeated once per physical container record. -/
theorem batch {K : ℝ} {outer input count mask encode sat : ℕ → ℝ}
    (hK : 0 < K) (hG : ∀ᶠ b in atTop, 0 ≤ G b)
    (ho : Majorized G outer) (hi : Majorized G input) (hc : Majorized G count)
    (hm : Majorized G mask) (he : Majorized G encode) (hs : Majorized G sat)
    (hpos : ∀ᶠ b in atTop, 0 ≤ 1 + mask b + encode b + sat b) :
    Majorized G (fun b => K * (1 + outer b + input b + (count b + 1) *
      (1 + mask b + encode b + sat b))) := by
  have h1 := const hG 1
  exact (((h1.add ho hG).add hi hG).add
    ((hc.add h1 hG).mul (((h1.add hm hG).add he hG).add hs hG) hpos) hG).const_mul hK

end Majorized
end Sudoku.Frontier.DigitBatchRate

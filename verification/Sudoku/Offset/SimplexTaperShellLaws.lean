import Sudoku.Offset.SimplexTaperShellPoly

/-! The projected variable multiplications commute. The compressed translation
has unit diagonal and only lowers degrees within the shell. -/
namespace Sudoku.Frontier.SimplexTaperShellLaws
open Finset MvPolynomial SimplexTaperSize SimplexTaperShellPoly
open SimplexTaperPoly (shift translate)
noncomputable section

variable {h S J : ℕ} {K : Type} [CommRing K]
local notation "P" => MvPolynomial (Fin h) K
local notation "B" => Key h S J

theorem grade (i : Fin h) (a b : B)
    (e : Finsupp.single i 1 + powers a = powers b) :
    weight b.1 none + 1 = weight a.1 none := by
  have ha := power_total a
  have hb := power_total b
  rw [← e, bump] at hb
  omega

theorem product (i j : Fin h) (a b : B) :
    (mult K S J i * mult K S J j) b a =
      if Finsupp.single i 1 + (Finsupp.single j 1 + powers a) = powers b then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha : weight a.1 none = 0
  · have no (c : B) : Finsupp.single j 1 + powers a ≠ powers c := by
      intro eq
      have := grade j a c eq
      omega
    have ne : Finsupp.single i 1 + (Finsupp.single j 1 + powers a) ≠ powers b := by
      intro e
      have ea := power_total a
      have eb := power_total b
      rw [← e, bump, bump] at eb
      omega
    simp [mult,no,ne]
  · obtain ⟨c,hc⟩ := raise j a ha
    rw [sum_eq_single c]
    · simp [mult,hc]
    · intro d _ hd
      have ne : Finsupp.single j 1 + powers a ≠ powers d :=
        fun eq => hd (powers_injective (eq.symm.trans hc.symm))
      simp [mult,ne]
    · simp

theorem commute (S J : ℕ) (i j : Fin h) :
    Commute (mult K S J i) (mult K S J j) := by
  show mult K S J i * mult K S J j = mult K S J j * mult K S J i
  ext b a
  rw [product, product, add_left_comm]

def degree (a : B) := ∑ i, powers a i

theorem degree_gap (a : B) : degree a ≤ S ∧ S - degree a ≤ J := by
  unfold degree
  have := power_total a
  have := shell_fit a
  omega

theorem raises (i : Fin h) (a b : B) (hab : mult K S J i b a ≠ 0) :
    degree a + 1 = degree b := by
  have he : Finsupp.single i 1 + powers a = powers b := by
    by_contra hn
    simp [mult, hn] at hab
  unfold degree
  rw [← he, bump, Nat.add_comm]

theorem lowers (a b : B) : degree a ≤ degree b + J := by
  have := degree_gap a
  have := degree_gap b
  omega

variable [Nontrivial K]

theorem leading (w : Fin h → K) (d : Fin h →₀ ℕ) :
    (shift w (monomial d 1)).coeff d = 1 := by
  by_cases z : d = 0
  · rw [z,monomial_zero',map_one,map_one]
    simp
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! none
    exact z (by ext j; simp [none])
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero hi
  let e := d - Finsupp.single i 1
  have eq : Finsupp.single i 1 + e = d := add_tsub_cancel_of_le hle
  have zero : (shift w (monomial e 1)).coeff d = 0 := by
    by_contra hn
    have hle' := (monomial_le_degreeOf i (mem_support_iff.mpr hn)).trans
      ((translate (d := e) w 1).2 i)
    have := congrFun (congrArg DFunLike.coe eq) i
    simp at this
    omega
  have ih := leading w e
  have r : shift w (monomial d 1) = (X i + C (w i)) * shift w (monomial e 1) := by
    rw [← show X i * monomial e 1 = (monomial d 1 : P) by rw [X,monomial_mul_monomial,eq,one_mul]]
    simp [shift]
  rw [r, add_mul]
  have g : (X i * shift w (monomial e 1)).coeff d = 1 := by
    simpa only [eq,ih] using coeff_X_mul e i (shift w (monomial e 1))
  simp [g,coeff_C_mul,zero]
termination_by ∑ i, d i
decreasing_by
  have e0 := bump i e
  rw [eq] at e0
  change (∑ j, e j) < ∑ j, d j
  rw [e0]; exact Nat.lt_add_of_pos_left (by decide : (0:ℕ) < 1)

theorem diagonal (w : Fin h → K) (a : B) : trans S J w a a = 1 :=
  leading w (powers a)

theorem support (w : Fin h → K) (a b : B) (hab : trans S J w b a ≠ 0) :
    powers b ≤ powers a := by
  have hs : powers b ∈ (output w a).support := mem_support_iff.mpr hab
  exact fun i => (monomial_le_degreeOf i hs).trans ((translate (d := powers a) w 1).2 i)

theorem triangular (w : Fin h → K) (a b : B) (hab : trans S J w b a ≠ 0) :
    a = b ∨ weight a.1 none < weight b.1 none := by
  have le := support w a b hab
  by_cases h : ∀ i, powers b i = powers a i
  · exact Or.inl (powers_injective (Finsupp.ext h)).symm
  push Not at h
  obtain ⟨j,hj⟩ := h
  have lt : (∑ i, powers b i) < ∑ i, powers a i := by
    exact sum_lt_sum (fun i _ => le i) ⟨j, mem_univ _, (le j).lt_of_ne hj⟩
  have ha := power_total a
  have hb := power_total b
  exact Or.inr (by omega)

end
end Sudoku.Frontier.SimplexTaperShellLaws

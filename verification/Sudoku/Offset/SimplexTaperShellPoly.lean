import Sudoku.Offset.SimplexTaperShell
import Sudoku.Offset.SimplexTaperPoly

/-! Polynomial translation and projected multiplication on a shell.
The failed commutator identities occur only in columns at the top degree
or rows at the bottom degree. -/
namespace Sudoku.Frontier.SimplexTaperShellPoly
open Finset MvPolynomial SimplexTaperSize SimplexTaperShell
open SimplexTaperPoly (shift)
noncomputable section

abbrev Key (h S J : ℕ) := ↥(shell h S J)

variable {h S J : ℕ} {K : Type} [CommRing K]
local notation "P" => MvPolynomial (Fin h) K
local notation "B" => Key h S J

def powers (a : B) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => weight a.1 (some i))

theorem powers_injective : Function.Injective (powers (h := h) (S := S) (J := J)) := by
  intro a b hab
  apply Subtype.ext
  apply (coords h S).injective
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.symm.injective hab

theorem power_total (a : B) :
    weight a.1 none + ∑ i, powers a i = S := by
  have ht := total a.1
  rw [Fintype.sum_option] at ht
  exact ht

theorem shell_fit (a : B) : weight a.1 none ≤ J := (mem_filter.mp a.2).2

theorem power_exists (d : Fin h →₀ ℕ) (t : ∑ i, d i ≤ S) (cap : S - ∑ i, d i ≤ J) :
    ∃ a : B, powers a = d := by
  let u : {x : Fin h → ℕ // ∑ i, x i ≤ S} := ⟨d,t⟩
  let a := (coords h S).symm u
  have eq : (fun i => weight a (some i)) = d := congrArg Subtype.val ((coords h S).apply_symm_apply u)
  have val (i : Fin h) : weight a (some i) = d i := congrFun eq i
  have e : weight a none ≤ J := by
    rw [slack]
    simp_rw [val]
    exact cap
  refine ⟨⟨a, mem_filter.mpr ⟨mem_univ _,e⟩⟩, ?_⟩
  ext i
  exact val i

theorem bump (i : Fin h) (d : Fin h →₀ ℕ) :
    ∑ j : Fin h, (Finsupp.single i 1 + d : Fin h →₀ ℕ) j = 1 + ∑ j, d j := by
  simp [sum_add_distrib, Finsupp.single_apply]

theorem raise (i : Fin h) (a : B) (ha : weight a.1 none ≠ 0) :
    ∃ b : B, powers b = Finsupp.single i 1 + powers a := by
  have := power_total a
  have := shell_fit a
  apply power_exists
  · rw [bump]; omega
  · rw [bump]; omega

theorem lower (i : Fin h) (b : B) (hb : weight b.1 none ≠ J)
    (hi : i ∈ (powers b).support) :
    ∃ a : B, Finsupp.single i 1 + powers a = powers b := by
  have hle : Finsupp.single i 1 ≤ powers b := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let d := powers b - Finsupp.single i 1
  have e : Finsupp.single i 1 + d = powers b := add_tsub_cancel_of_le hle
  have sum := bump i d
  rw [e] at sum
  have := power_total b
  have := shell_fit b
  obtain ⟨a, ae⟩ := power_exists (S := S) (J := J) d (by omega) (by omega)
  exact ⟨a, by rw [ae,e]⟩

def mult (K : Type) [CommRing K] (S J : ℕ) (i : Fin h) :
    Matrix (Key h S J) (Key h S J) K :=
  Matrix.of fun b a => if Finsupp.single i 1 + powers a = powers b then 1 else 0

def output (w : Fin h → K) (a : B) : P := shift w (monomial (powers a) 1)

def trans (S J : ℕ) (w : Fin h → K) :
    Matrix (Key h S J) (Key h S J) K :=
  Matrix.of fun b a => (output w a).coeff (powers b)

theorem first (i : Fin h) (w : Fin h → K) (a b : B) (hb : weight b.1 none ≠ J) :
    (mult K S J i * trans S J w) b a = (X i * output w a).coeff (powers b) := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ (powers b).support
  · obtain ⟨c, hc⟩ := lower i b hb hi
    rw [sum_eq_single c, ← hc, coeff_X_mul]
    · simp [mult,trans,hc]
    · intro d _ hd
      have ne : Finsupp.single i 1 + powers d ≠ powers b :=
        fun e => hd (powers_injective (add_left_cancel (e.trans hc.symm)))
      simp [mult,ne]
    · simp
  · simp only [coeff_X_mul', hi, ↓reduceIte]
    apply sum_eq_zero
    intro c _
    have ne : Finsupp.single i 1 + powers c ≠ powers b := by
      intro eq
      apply hi
      rw [← eq, Finsupp.mem_support_iff]
      simp
    simp [mult,ne]

theorem second (i : Fin h) (w : Fin h → K) (a b : B) (ha : weight a.1 none ≠ 0) :
    (trans S J w * mult K S J i) b a =
    ((X i + C (w i)) * output w a).coeff (powers b) := by
  obtain ⟨c, hc⟩ := raise i a ha
  have e : output w c = (X i + C (w i)) * output w a := by
    unfold output
    rw [hc, ← show (X i : P) * monomial (powers a) 1 =
      monomial (Finsupp.single i 1 + powers a) 1 by
        rw [X,monomial_mul_monomial,one_mul]]
    rw [map_mul]
    simp [shift]
  rw [Matrix.mul_apply, sum_eq_single c]
  · simp [mult,trans,hc,e]
  · intro d _ hd
    have ne : Finsupp.single i 1 + powers a ≠ powers d :=
      fun eq => hd (powers_injective (eq.symm.trans hc.symm))
    simp [mult,ne]
  · simp

theorem vanish (i : Fin h) (w : Fin h → K) (a b : B)
    (ha : weight a.1 none ≠ 0) (hb : weight b.1 none ≠ J) :
    SimplexTaperKernel.defect (mult K S J i) (trans S J w) (w i) b a = 0 := by
  rw [SimplexTaperKernel.defect, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    first i w a b hb, second i w a b ha, add_mul]
  simp [trans,coeff_C_mul]


def strip (h S J j : ℕ) : Finset (Key h S J) :=
  univ.filter fun a => weight a.1 none = j

theorem strip_count (h S J j : ℕ) (hj : j ≤ J) :
    (strip h S J j).card = (face h S j none).card := by
  refine card_bij (fun a _ => a.val)
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ hab => Subtype.ext hab) ?_
  intro a ha
  have e : weight a none = j := (mem_filter.mp ha).2
  exact ⟨⟨a, mem_filter.mpr ⟨mem_univ _,e.trans_le hj⟩⟩, mem_filter.mpr ⟨mem_univ _,e⟩, rfl⟩

/-- Splitting the boundary factorization keeps the rows of U independent
of the translation. Only the smaller term reads columns of L. -/
theorem factor (i : Fin h) (w : Fin h → K) (L U : Matrix B B K) (x y : B) :
    let D := SimplexTaperKernel.defect (mult K S J i) (trans S J w) (w i)
    (L * D * U) x y =
      (∑ a ∈ strip h S J 0, (L * D) x a * U a y) +
      (∑ b ∈ strip h S J J, L x b *
        ∑ a ∈ (strip h S J 0)ᶜ, D b a * U a y) := by
  intro D
  rw [Matrix.mul_apply, ← sum_add_sum_compl (strip h S J 0)]
  congr 1
  simp only [Matrix.mul_apply, sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]
  symm
  refine sum_subset (subset_univ _) fun b _ hb => sum_eq_zero fun a ha => ?_
  have nb : weight b.1 none ≠ J := fun e => hb (mem_filter.mpr ⟨mem_univ _,e⟩)
  have na : weight a.1 none ≠ 0 :=
    fun e => (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show D b a = 0 from vanish i w a b na nb, zero_mul, mul_zero]

theorem rates {h J q : ℕ} (hq : 1 ≤ q) (hh : 2*q ≤ h) (hJ : q ≤ J) :
    let S := h*(J/q)
    (strip h S J 0).card * J ≤ 2*q*Fintype.card (Key h S J) ∧
    (strip h S J J).card * 2^(q-1) ≤ Fintype.card (Key h S J) ∧
    Fintype.card (Key h S J) ≤ (4*(J/q))^h := by
  intro s
  rw [strip_count _ _ _ _ (Nat.zero_le _), strip_count _ _ _ _ le_rfl, Fintype.card_coe]
  obtain ⟨_,hi,lo⟩ := SimplexTaperShell.taper hq hh hJ
  exact ⟨hi,lo,SimplexTaperShell.dimension (Nat.div_pos hJ hq) le_rfl⟩

end
end Sudoku.Frontier.SimplexTaperShellPoly

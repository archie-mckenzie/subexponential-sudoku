import Sudoku.SATFamilyExecution

/-! Numeric shape bounds apply to any actual list of width-three formulas,
including formulas using the native compact incidence indexing. -/

namespace Sudoku.SATFamilyShape

open OAI.Algorithms.SubexponentialSAT
open SATFormulaBatchExecution UniformRecoveryRuntime

abbrev Formula := SATFormulaBatchExecution.Formula

theorem formula_input_bound (b : ℕ) (F : Formula)
    (hw : SAT.WidthAtMost 3 F.2) (hc : F.2.card ≤ 4 * F.1)
    (hv : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4) :
    Encoding.formulaBitLength F.2 ≤ SATBatchUniformRuntime.inputBound b := by
  have hbits : (Encoding.formulaBitLength F.2 : ℝ) + 1 ≤
      128 * ((F.1 : ℝ) + 1) ^ 2 := by
    exact_mod_cast SATRuntimeEnvelope.formulaBitLength_le F.1 F.2 hw hc
  have hpoly := variables_polynomial_bound b F hv
  have hreal : (Encoding.formulaBitLength F.2 : ℝ) ≤ 12800 * ((b : ℝ) + 1) ^ 12 := by
    calc
      _ ≤ 128 * ((F.1 : ℝ) + 1) ^ 2 := by linarith
      _ ≤ 128 * (10 * ((b : ℝ) + 1) ^ 6) ^ 2 := by gcongr
      _ = _ := by ring
  unfold SATBatchUniformRuntime.inputBound
  exact_mod_cast hreal

theorem formula_runtime_bound (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d b : ℕ) (F : Formula)
    (hw : SAT.WidthAtMost 3 F.2) (hc : F.2.card ≤ 4 * F.1)
    (hv : F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4)
    (he : SparsifierRuntime.satExponent F.1 ≤ satBudget b) :
    formulaRuntime C A d F ≤ uniformBound C A d b := by
  let P : ℝ := (C + 1) * 12800 ^ d * ((b : ℝ) + 1) ^ (12 * d)
  let E : ℝ := Real.exp ((A * Real.log 2) * satBudget b)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hb : (1 : ℝ) ≤ branchBound b := by
    exact_mod_cast (Nat.one_le_of_lt (branchBound_pos b))
  have hfirst : formulaRuntime C A d F ≤ P * E := by
    apply (formula_runtimeBound_le C A hC d b F hw hc hv).trans
    dsimp [P, E]
    gcongr
    · linarith
  calc
    _ ≤ P * E := hfirst
    _ ≤ (branchBound b : ℝ) * (P * E) :=
      le_mul_of_one_le_left (mul_nonneg hP hE) hb
    _ = uniformBound C A d b := by unfold uniformBound; dsimp [P, E]; ring

/-- Only the physical list length is counted; no deduplication identity is
needed when constructing the uniform batch execution bound. -/
theorem shape_of_numeric (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d b : ℕ) (forms : List Formula)
    (hcount : forms.length ≤ branchBound b)
    (hformula : ∀ F ∈ forms,
      SAT.WidthAtMost 3 F.2 ∧ F.2.card ≤ 4 * F.1 ∧
      F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 ∧
      SparsifierRuntime.satExponent F.1 ≤ satBudget b) :
    SATFamilyExecution.Shape C A d b forms := by
  refine ⟨hcount, ?_⟩
  intro F hF
  obtain ⟨hw, hc, hv, he⟩ := hformula F hF
  exact ⟨formula_runtime_bound C A hC hA d b F hw hc hv he,
    formula_input_bound b F hw hc hv⟩

private theorem sum_map_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- The summed source allowance is uniformly bounded even when repeated
formulas occur in the native serializer's physical list. -/
theorem sourceBound_uniform {r s l : ℕ} (sat : BitProgram.Program r s l)
    (C A : ℝ) (d b : ℕ) (forms : List Formula)
    (hshape : SATFamilyExecution.Shape C A d b forms) :
    SATFormulaBatchExecution.sourceBound C A d r s forms ≤
      SATBatchUniformRuntime.runtime sat C A d b := by
  have htimes := sum_map_le forms (formulaTime C A d) (Nat.ceil (uniformBound C A d b))
    (fun F hF => Nat.ceil_mono (hshape.2 F hF).1)
  have hbits := sum_map_le forms (fun F => Encoding.formulaBitLength F.2)
    (SATBatchUniformRuntime.inputBound b) (fun F hF => (hshape.2 F hF).2)
  calc
    _ ≤ 3 * (Nat.ceil (uniformBound C A d b) * forms.length) +
        9 * (SATBatchUniformRuntime.inputBound b * forms.length) +
        (3 * s + r + 20) * forms.length + 9 := by
      unfold SATFormulaBatchExecution.sourceBound
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 3 htimes) (Nat.mul_le_mul_left 9 hbits)) _) 9
    _ = (3 * Nat.ceil (uniformBound C A d b) + 9 * SATBatchUniformRuntime.inputBound b +
        3 * s + r + 20) * forms.length + 9 := by ring
    _ ≤ (3 * Nat.ceil (uniformBound C A d b) + 9 * SATBatchUniformRuntime.inputBound b +
        3 * s + r + 20) * branchBound b + 9 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hshape.1) 9
    _ ≤ SATBatchUniformRuntime.runtime sat C A d b := by
      unfold SATBatchUniformRuntime.runtime
      exact Nat.le_mul_of_pos_left _ (SATBatchPrimitive.overhead_pos sat)

end Sudoku.SATFamilyShape

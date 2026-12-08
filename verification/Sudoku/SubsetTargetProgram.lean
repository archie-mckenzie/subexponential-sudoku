import OAI.Algorithms.SubexponentialSAT.SqrtLog.SupportProgramSupports
import Sudoku.CanonicalEnumeration
import Sudoku.ComputableContainerSchedule

/-!
# Primitive generation of the sparsifier's target universes

The upstream bounded-support generator is a fixed Boolean-stack program.
This module identifies its actual output with `CanonicalEnumeration.targets`
and transfers its primitive transition bound. The input boundary has the
universe size and the strict weight budget loaded on two unary stacks;
loading these parameters belongs to the surrounding preprocessing driver.
-/

namespace Sudoku.SubsetTargetProgram

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators Topology
open Filter Asymptotics

abbrev generator := SqrtLog.SupportProgram.program

def targetCount (n r : ℕ) : ℕ := ∑ j ∈ Finset.range (r + 1), n.choose j

/-- Fixed compiler overhead, independent of the input universe. -/
noncomputable def constant : ℕ := 4000 * (BitProgram.primitiveOverhead generator + 1)

noncomputable def bound (n r : ℕ) : ℕ := constant * (n + 1) * (n + r + 2) * targetCount n r

def sourceBound (n r : ℕ) : ℕ := 4000 * (n + 1) * (n + r + 2) * targetCount n r

def inputState (n r : ℕ) : StructuredCalls.State 10 10 :=
  SqrtLog.SupportProgram.inputState (List.replicate n false) (List.replicate (r + 1) false)

/-- A caller may retain arbitrary register values. The actual source program
only requires its two parameter stacks and an empty private workspace. -/
theorem source_targets_of_state (a : StructuredCalls.State 10 10)
    (quota : List Bool) (n r : ℕ)
    (hready : SqrtLog.SupportProgram.Init.Empty quota a)
    (hdepth : (a.stacks 8).length = n) (hquota : quota.length = r + 1) :
    ∃ (b : StructuredCalls.State 10 10) (ss : List (Finset (Fin n))),
      ss.Nodup ∧
      ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 r ∧
      ss.length = targetCount n r ∧
      b.stacks 0 = ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask) ∧
      b.stacks 9 = quota ∧
      BitProgram.RunsIn generator (sourceBound n r)
        (a.withPC (some generator.entry)) (b.withPC none) := by
  have h := SqrtLog.SupportProgram.program_runsIn quota a hready
  simp only [hdepth, hquota] at h
  obtain ⟨b, rows, hcorrect, hout, hbudget, hrun⟩ := h
  let ss := SqrtLog.SupportProgram.supports n rows
  refine ⟨b, ss, SqrtLog.SupportProgram.supports_nodup n (r + 1) rows hcorrect,
    ?_, SqrtLog.SupportProgram.supports_length n (r + 1) rows hcorrect,
    ?_, hbudget, hrun.mono ?_⟩
  · ext s
    simp only [List.mem_toFinset, ss,
      SqrtLog.SupportProgram.mem_supports n (r + 1) rows hcorrect,
      CanonicalEnumeration.mem_targets, Finset.subset_univ, true_and, one_mul]
    omega
  · change b.stacks 0 = ProgramEncoding.encodeRecords
      ((SqrtLog.SupportProgram.supports n rows).map SqrtLog.Squarefree.encodeMask)
    rw [SqrtLog.SupportProgram.supports_encode n (r + 1) rows hcorrect]
    exact hout
  · simpa only [sourceBound, targetCount, SqrtLog.SupportProgram.count,
      Nat.add_assoc] using SqrtLog.SupportProgram.total_cost_le n (r + 1) (by omega)

theorem source_targets_of_counters (depth quota : List Bool) (n r : ℕ)
    (hdepth : depth.length = n) (hquota : quota.length = r + 1) :
    ∃ (b : StructuredCalls.State 10 10) (ss : List (Finset (Fin n))),
      ss.Nodup ∧
      ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 r ∧
      ss.length = targetCount n r ∧
      b.stacks 0 = ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask) ∧
      b.stacks 9 = quota ∧
      BitProgram.RunsIn generator (sourceBound n r)
        ((SqrtLog.SupportProgram.inputState depth quota).withPC (some generator.entry))
        (b.withPC none) := by
  apply source_targets_of_state _ quota n r
  · constructor
    · intro i hi8 hi9
      simp [SqrtLog.SupportProgram.inputState, hi8, hi9]
    · simp [SqrtLog.SupportProgram.inputState]
  · simpa only [SqrtLog.SupportProgram.inputState, ↓reduceIte] using hdepth
  · exact hquota

/-- The already compiled generator produces exactly the small-union targets,
with a bound on actual primitive transitions and actual output tape content.
No unimplemented enumeration oracle occurs in this statement. -/
theorem primitive_targets_of_counters (depth quota : List Bool) (n r : ℕ)
    (hdepth : depth.length = n) (hquota : quota.length = r + 1) :
    ∃ (b : StructuredCalls.State 10 10) (ss : List (Finset (Fin n))),
      ss.Nodup ∧
      ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 r ∧
      ss.length = targetCount n r ∧
      b.stacks 0 = ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask) ∧
      Computation.RunsIn (BitProgram.primitive generator).step (bound n r)
        (BitProgram.primitiveCfg generator
          ((SqrtLog.SupportProgram.inputState depth quota).withPC (some generator.entry)))
        (BitProgram.primitiveCfg generator (b.withPC none)) := by
  have h := SqrtLog.SupportProgram.primitive_runsIn depth quota (by omega)
  simp only [hdepth, hquota] at h
  obtain ⟨b, rows, hcorrect, hout, hrun⟩ := h
  let ss := SqrtLog.SupportProgram.supports n rows
  refine ⟨b, ss, SqrtLog.SupportProgram.supports_nodup n (r + 1) rows hcorrect,
    ?_, SqrtLog.SupportProgram.supports_length n (r + 1) rows hcorrect, ?_, hrun.mono ?_⟩
  · ext s
    simp only [List.mem_toFinset, ss,
      SqrtLog.SupportProgram.mem_supports n (r + 1) rows hcorrect,
      CanonicalEnumeration.mem_targets,
      Finset.subset_univ, true_and, one_mul]
    omega
  · change b.stacks 0 = ProgramEncoding.encodeRecords
      ((SqrtLog.SupportProgram.supports n rows).map SqrtLog.Squarefree.encodeMask)
    rw [SqrtLog.SupportProgram.supports_encode n (r + 1) rows hcorrect]
    exact hout
  · have numeric (c n r z : ℕ) :
        c * (4000 * (n + 1) * (n + (r + 1) + 1) * z) ≤
          (4000 * (c + 1)) * (n + 1) * (n + r + 2) * z := by
      have h := Nat.mul_le_mul_right (4000 * (n + 1) * (n + r + 2) * z) (Nat.le_succ c)
      simp only [Nat.succ_eq_add_one] at h
      convert h using 1 <;> ring
    exact numeric (BitProgram.primitiveOverhead generator) n r (targetCount n r)

theorem primitive_targets (n r : ℕ) :
    ∃ (b : StructuredCalls.State 10 10) (ss : List (Finset (Fin n))),
      ss.Nodup ∧
      ss.toFinset = CanonicalEnumeration.targets Finset.univ 1 r ∧
      ss.length = targetCount n r ∧
      b.stacks 0 = ProgramEncoding.encodeRecords (ss.map SqrtLog.Squarefree.encodeMask) ∧
      Computation.RunsIn (BitProgram.primitive generator).step (bound n r)
        (BitProgram.primitiveCfg generator ((inputState n r).withPC (some generator.entry)))
        (BitProgram.primitiveCfg generator (b.withPC none)) :=
  primitive_targets_of_counters (List.replicate n false) (List.replicate (r + 1) false)
    n r (by simp) (by simp)

theorem targetCount_pos (n r : ℕ) : 0 < targetCount n r := by
  have hm : List.replicate n false ∈ SqrtLog.SupportProgram.masks n (r + 1) := by simp [List.count_replicate]
  have hl : 0 < (SqrtLog.SupportProgram.masks n (r + 1)).length :=
    List.length_pos_iff.mpr (by intro he; simp [he] at hm)
  simpa [SqrtLog.SupportProgram.count, targetCount] using hl

theorem bound_pos (n r : ℕ) : 0 < bound n r := by
  have hc : 0 < constant := by unfold constant; positivity
  unfold bound
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc (by omega)) (by omega))
    (targetCount_pos n r)

/-- On the executable schedule the primitive target generator is bounded
by a fixed polynomial times the already proved fingerprint bound. -/
theorem eventually_bound_le :
    ∀ᶠ n : ℕ in atTop,
      bound n (4 * ComputableContainerSchedule.fingerprintLimit n) ≤
        (2 * constant) * (n + 1) ^ 2 *
          ComputableContainerSchedule.degree n ^
            ComputableContainerSchedule.fingerprintLimit n := by
  filter_upwards [ComputableContainerSchedule.eventually_fingerprint_parameters,
    ComputableContainerSchedule.eventually_entropy_budget] with n hp hb
  have hfactor : n + 4 * ComputableContainerSchedule.fingerprintLimit n + 2 ≤
      2 * (n + 1) := by omega
  have hcount : targetCount n (4 * ComputableContainerSchedule.fingerprintLimit n) ≤
      ComputableContainerSchedule.degree n ^
        ComputableContainerSchedule.fingerprintLimit n := hb.le
  unfold bound
  calc
    _ ≤ constant * (n + 1) * (2 * (n + 1)) *
        (ComputableContainerSchedule.degree n ^
          ComputableContainerSchedule.fingerprintLimit n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hfactor) hcount
    _ = _ := by
      have rearrange (c n z : ℕ) :
          c * (n + 1) * (2 * (n + 1)) * z = (2 * c) * (n + 1) ^ 2 * z := by ring
      exact rearrange constant n _

private theorem bounded_log_small (f g : ℕ → ℕ) (K : ℕ)
    (hf : ∀ n, 0 < f n) (hK : 0 < K) (hgpos : ∀ n, 0 < g n)
    (hg : (fun n => Real.log (g n)) =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hb : ∀ᶠ n : ℕ in atTop, f n ≤ K * (n + 1) ^ 2 * g n) :
    (fun n => Real.log (f n)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hc : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hconst : (fun _n : ℕ => Real.log (K : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    simpa only [Function.comp_def, Function.id_def] using
      (isLittleO_const_id_atTop (Real.log (K : ℝ))).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : (fun n : ℕ => Real.log ((n : ℝ) + 1)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    apply (isLittleO_iff_tendsto (fun n hn => by simp [hn])).mpr
    exact MeasurementBudget.tendsto_log_succ_div
  have ht := (hconst.add (hlog.const_mul_left 2)).add hg
  apply (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO ht
  filter_upwards [hb] with n hn
  have hp : (0 : ℝ) < f n := Nat.cast_pos.mpr (hf n)
  have hone : (1 : ℝ) ≤ f n := Nat.one_le_cast.mpr (Nat.one_le_of_lt (hf n))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hone)]
  have hd : (0 : ℝ) < g n := Nat.cast_pos.mpr (hgpos n)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnne : ((n : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hnpos.ne'
  have hcast : (f n : ℝ) ≤ (K : ℝ) * ((n : ℝ) + 1) ^ 2 * (g n : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h
  calc
    _ ≤ Real.log ((K : ℝ) * ((n : ℝ) + 1) ^ 2 * (g n : ℝ)) := by
      exact Real.log_le_log hp hcast
    _ = Real.log (K : ℝ) + 2 * Real.log ((n : ℝ) + 1) + Real.log (g n) := by
      rw [Real.log_mul (mul_ne_zero hc.ne' hnne) hd.ne',
        Real.log_mul hc.ne' hnne, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
    _ ≤ _ := le_rfl

/-- This is a subexponential bound on an actual primitive enumeration run,
after its two input parameters have been loaded. -/
theorem bound_subexponential :
    (fun n : ℕ => Real.log (bound n (4 * ComputableContainerSchedule.fingerprintLimit n)))
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply bounded_log_small _ _ (2 * constant)
    (fun n => bound_pos n _) _ _
    ComputableContainerSchedule.fingerprint_log_isLittleO eventually_bound_le
  · exact Nat.mul_pos (by decide) (by unfold constant; positivity)
  · intro n
    exact pow_pos (ContainerEntropy.degree_pos _ _) _

end Sudoku.SubsetTargetProgram

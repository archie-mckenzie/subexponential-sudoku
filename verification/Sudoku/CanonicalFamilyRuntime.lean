import Sudoku.CanonicalFamilyProgram

/-!
# Uniform runtime for the executing canonical-family program

The target iterator executes the concrete callback once per supplied target.
The final native filter scans the emitted family. Both costs are included in
one fixed polynomial, and the primitive-machine constant depends only on the
single finite program. The execution theorems explicitly retain the prepared
input-state hypotheses; preparing those input streams is a separate stage.
-/

namespace Sudoku.CanonicalFamilyRuntime

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open OAI.Algorithms.SubexponentialSAT
open BitProgram

abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)
abbrev Data := StructuredProgram.State 32 64

def sourceBound (m B K W J : ℕ) : ℕ :=
  10000000000000000 * (m + B + K + W + J + 2) ^ 7

/-- This coefficient is fixed by the finite instruction table, independently
of candidate count, target count, binary widths, or the particular board. -/
noncomputable def primitiveCoefficient : ℕ :=
  BitProgram.primitiveOverhead CanonicalFamilyProgram.program * 10000000000000000

theorem bound_le_polynomial (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    CanonicalFamilyProgram.bound sentinel masks family selection initialBudget limit K W ≤
      sourceBound family.length masks.length K W limit.length := by
  let Z := family.length + masks.length + K + W + limit.length + 2
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hB : masks.length ≤ Z := by dsimp [Z]; omega
  have hB1 : masks.length + 1 ≤ Z := by dsimp [Z]; omega
  have hK : K ≤ Z := by dsimp [Z]; omega
  have hMJ : family.length + limit.length + 1 ≤ Z := by dsimp [Z]; omega
  have h16 : Z ≤ Z ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 6)
  have h27 : Z ^ 2 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 7)
  have h67 : Z ^ 6 ≤ Z ^ 7 := Nat.pow_le_pow_right hZ (by decide : 6 ≤ 7)
  have hOne6 : 1 ≤ Z ^ 6 := hZ1.trans h16
  have hOne7 : 1 ≤ Z ^ 7 := hOne6.trans h67
  have hcallback : ∀ target ∈ masks,
      CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W target ≤
        1000000000000000 * Z ^ 6 := by
    intro target ht
    calc
      _ ≤ 1000000000000000 * (family.length + masks.length + K + W + 2) ^ 6 :=
        CanonicalCallbackRuntime.cost_le_polynomial sentinel masks family selection initialBudget
          target K W hm ht (hcompatible target ht) hselection hs hb hw
      _ ≤ 1000000000000000 * Z ^ 6 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by dsimp [Z]; omega) 6
  have hiteration := CanonicalTargetDriver.iteration_budget_le
    (CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W)
    masks K (1000000000000000 * Z ^ 6) hm hcallback
  have hper : 6 * K + 1000000000000000 * Z ^ 6 + 7 ≤
      1000000000000013 * Z ^ 6 := by
    have hk6 := hK.trans h16
    omega
  have htotal : masks.length * (6 * K + 1000000000000000 * Z ^ 6 + 7) ≤
      1000000000000013 * Z ^ 7 := by
    calc
      _ ≤ Z * (1000000000000013 * Z ^ 6) := Nat.mul_le_mul hB hper
      _ = 1000000000000013 * Z ^ 7 := by ring
  have hfilter : CanonicalFamilyFilter.bound masks.length family.length limit.length ≤
      100 * Z ^ 7 := by
    calc
      _ ≤ 100 * Z * Z := by
        unfold CanonicalFamilyFilter.bound
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB1) hMJ
      _ = 100 * Z ^ 2 := by ring
      _ ≤ 100 * Z ^ 7 := Nat.mul_le_mul_left _ h27
  change CanonicalFamilyProgram.bound sentinel masks family selection initialBudget limit K W ≤
    10000000000000000 * Z ^ 7
  unfold CanonicalFamilyProgram.bound
  omega

/-- The complete target iteration and filter execute within the uniform
polynomial from the explicitly prepared machine state. -/
theorem source_runs_polynomial (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data)
    (hi : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit) :
    ∃ final,
      CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ∧
      final.stacks 58 = ProgramEncoding.encodeRecords
        (CanonicalFamilyProgram.rows sentinel masks family selection initialBudget limit) ∧
      RunsIn CanonicalFamilyProgram.program
        (sourceBound family.length masks.length K W limit.length)
        ((CanonicalFamilyProgram.inputState base masks).withPC
          (some CanonicalFamilyProgram.program.entry)) (final.withPC none) := by
  obtain ⟨final, hf, h43, h44, h59, h58, t, ht, htrace⟩ :=
    CanonicalFamilyProgram.program_runs sentinel masks family selection initialBudget limit K W
      hm hcompatible hselection hs hb hw base hi hout hlimit
  refine ⟨final, hf, h43, h44, h59, h58, t, ht.trans ?_, htrace⟩
  exact bound_le_polynomial sentinel masks family selection initialBudget limit K W
    hm hcompatible hselection hs hb hw

/-- The same fixed polynomial controls actual primitive transitions, with
a constant determined solely by compilation of the fixed family program. -/
theorem primitive_runs_polynomial (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget limit : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : ∀ target ∈ masks,
      SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (base : Data)
    (hi : CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget base)
    (hout : base.stacks 58 = ProgramEncoding.encodeRecords [])
    (hlimit : base.stacks 59 = limit) :
    ∃ final,
      CanonicalRecoveryCallback.Invariant sentinel masks family selection initialBudget final ∧
      final.stacks 43 = [] ∧ final.stacks 44 = [] ∧ final.stacks 59 = limit ∧
      final.stacks 58 = ProgramEncoding.encodeRecords
        (CanonicalFamilyProgram.rows sentinel masks family selection initialBudget limit) ∧
      Computation.RunsIn (BitProgram.primitive CanonicalFamilyProgram.program).step
        (primitiveCoefficient *
          (family.length + masks.length + K + W + limit.length + 2) ^ 7)
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program
          ((CanonicalFamilyProgram.inputState base masks).withPC
            (some CanonicalFamilyProgram.program.entry)))
        (BitProgram.primitiveCfg CanonicalFamilyProgram.program (final.withPC none)) := by
  obtain ⟨final, hf, h43, h44, h59, h58, t, ht, htrace⟩ :=
    CanonicalFamilyProgram.primitive_runs sentinel masks family selection initialBudget limit K W
      hm hcompatible hselection hs hb hw base hi hout hlimit
  have hbound := Nat.mul_le_mul_left (BitProgram.primitiveOverhead CanonicalFamilyProgram.program)
    (bound_le_polynomial sentinel masks family selection initialBudget limit K W
      hm hcompatible hselection hs hb hw)
  have hpoly : BitProgram.primitiveOverhead CanonicalFamilyProgram.program *
      sourceBound family.length masks.length K W limit.length =
      primitiveCoefficient * (family.length + masks.length + K + W + limit.length + 2) ^ 7 := by
    exact (Nat.mul_assoc
      (BitProgram.primitiveOverhead CanonicalFamilyProgram.program)
      10000000000000000
      ((family.length + masks.length + K + W + limit.length + 2) ^ 7)).symm
  exact ⟨final, hf, h43, h44, h59, h58, t, (ht.trans hbound).trans_eq hpoly, htrace⟩

end Sudoku.CanonicalFamilyRuntime

import Sudoku.CanonicalRecoveryCallback

/-!
# A fixed polynomial bound for the executing canonical callback

The bound includes construction of the framed query, the first weighted-DP
execution, all deletion queries, copying their words, emitting the result,
and clearing the workspace. The optimum word may contain high zero padding;
the deletion-query bound therefore uses the larger width `W + family.length`.
-/

namespace Sudoku.CanonicalCallbackRuntime

open OAI.Algorithms.SubexponentialSAT

abbrev Word := List Bool
abbrev Records := List Word
abbrev Family := List (Word × Word)

theorem context_length (sentinel : Word) (masks : Records) (target : Word)
    (family : Family) (bits : Word) :
    (CanonicalDPRecoverySource.context sentinel masks target family bits).length =
      2 * CanonicalRecoverQuery.fieldLength sentinel masks target family bits + 5 := by
  simp only [CanonicalDPRecoverySource.context, SmallCoverDPQueryEntry.context,
    List.length_append, Encoding.length_frame, CanonicalRecoverQuery.fieldLength]
  omega

/-- The cost is the bound attached to the actual fixed callback program.
There is no callback-execution or oracle-runtime hypothesis in this theorem. -/
theorem cost_le_polynomial (sentinel : Word) (masks : Records) (family : Family)
    (selection initialBudget target : Word) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (htarget : target ∈ masks)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length)
    (hs : sentinel.length ≤ W) (hb : initialBudget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W target ≤
      1000000000000000 * (family.length + masks.length + K + W + 2) ^ 6 := by
  let Z := family.length + masks.length + K + W + 2
  let bits := CanonicalDPRecoverySource.optimumWord sentinel masks target family selection
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hM1 : family.length + 1 ≤ Z := by dsimp [Z]; omega
  have hB : masks.length ≤ Z := by dsimp [Z]; omega
  have hK1 : K + 1 ≤ Z := by dsimp [Z]; omega
  have hKW : K + W + 1 ≤ Z := by dsimp [Z]; omega
  have hWM : W + family.length ≤ Z := by dsimp [Z]; omega
  have hW : W ≤ Z := by omega
  have hM : family.length ≤ Z := by omega
  have hY : target.length ≤ K := hm target htarget
  have hYz : target.length ≤ Z := by omega
  have hbits : bits.length ≤ W + family.length :=
    CanonicalDPRecoverySource.optimumWord_width sentinel masks target family selection K W
      hm htarget hs hw
  have hbitsz : bits.length ≤ Z := hbits.trans hWM
  have h12 : Z ≤ Z ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 2)
  have h14 : Z ≤ Z ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 4)
  have h16 : Z ≤ Z ^ 6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZ (by decide : 1 ≤ 6)
  have h24 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 4)
  have h25 : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by decide : 2 ≤ 5)
  have h45 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ (by decide : 4 ≤ 5)
  have h46 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by decide : 4 ≤ 6)
  have h56 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ (by decide : 5 ≤ 6)
  have hOne2 : 1 ≤ Z ^ 2 := hZ1.trans h12
  have hOne4 : 1 ≤ Z ^ 4 := hZ1.trans h14
  have hOne5 : 1 ≤ Z ^ 5 := hOne4.trans h45
  have hOne6 : 1 ≤ Z ^ 6 := hZ1.trans h16
  have hG : (Encoding.encodeList id masks).length ≤ 3 * Z ^ 2 := by
    have hg := ProgramEncoding.encodeRecords_length_le masks K hm
    change (Encoding.encodeList id masks).length ≤ _ at hg
    calc
      _ ≤ 1 + (2 * K + 2) * masks.length := hg
      _ ≤ 1 + (2 * Z) * Z := by gcongr <;> omega
      _ ≤ 3 * Z ^ 2 := by nlinarith
  have hF : (Subexp.SelectorProgram.rawRecords family).length ≤ 2 * Z ^ 2 := by
    have hf := AssociativeScanBound.rawRecords_length_le K W family (fun pair hp =>
      ⟨(hcompatible pair hp).1.le.trans hY, hw pair hp⟩)
    calc
      _ ≤ family.length * (2 * K + 2 * W + 2) := hf
      _ ≤ Z * (2 * Z) := by gcongr <;> omega
      _ = 2 * Z ^ 2 := by ring
  have hL1 : CanonicalFirstQuery.fieldLength sentinel masks target family initialBudget ≤
      8 * Z ^ 2 := by
    unfold CanonicalFirstQuery.fieldLength SmallCoverDPQueryEntry.fieldLength
    omega
  have hL2 : CanonicalRecoverQuery.fieldLength sentinel masks target family bits ≤
      8 * Z ^ 2 := by
    unfold CanonicalRecoverQuery.fieldLength
    omega
  have hCtx : (CanonicalDPRecoverySource.context sentinel masks target family bits).length ≤
      21 * Z ^ 2 := by
    rw [context_length]
    omega
  have hT1 : SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K W ≤
      1000000 * Z ^ 4 :=
    SmallCoverDPQueryRuntime.uniformBudget_le_polynomial family.length masks.length K W
  have hT2 : SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K
      (W + family.length) ≤ 16000000 * Z ^ 4 := by
    calc
      _ ≤ 1000000 * (family.length + masks.length + K + (W + family.length) + 2) ^ 4 :=
        SmallCoverDPQueryRuntime.uniformBudget_le_polynomial _ _ _ _
      _ ≤ 1000000 * (2 * Z) ^ 4 := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by dsimp [Z]; omega) 4
      _ = 16000000 * Z ^ 4 := by ring
  have hFirst : CanonicalFirstQuery.allowance sentinel masks target family selection
      initialBudget K W ≤ 2000000000 * Z ^ 4 := by
    have hl := hL1.trans (Nat.mul_le_mul_left 8 h24)
    have hm4 := hM1.trans h14
    unfold CanonicalFirstQuery.allowance
    omega
  have hInner : 3 * SmallCoverDPQueryRuntime.uniformBudget family.length masks.length K
        (W + family.length) +
      30 * ((CanonicalDPRecoverySource.context sentinel masks target family bits).length +
        family.length + 1) + 3 * 35 + 20 + 80 ≤ 50000000 * Z ^ 4 := by
    have hc := hCtx.trans (Nat.mul_le_mul_left 21 h24)
    have hm4 := hM1.trans h14
    omega
  have hSource : CanonicalRecoverQuery.sourceAllowance sentinel masks target family bits K
      (W + family.length) ≤ 100000000 * Z ^ 5 := by
    unfold CanonicalRecoverQuery.sourceAllowance RecoveryProgramEntry.sourceBound
    calc
      _ ≤ Z * (50000000 * Z ^ 4) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul hM1 hInner) 1
      _ = 50000000 * Z ^ 5 + 1 := by ring
      _ ≤ 100000000 * Z ^ 5 := by omega
  have hRecovery : CanonicalRecoverQuery.budget sentinel masks target family bits K
      (W + family.length) ≤ 1000000000000 * Z ^ 5 := by
    have hl := hL2.trans (Nat.mul_le_mul_left 8 h25)
    have hm5 := (hM1.trans h14).trans h45
    unfold CanonicalRecoverQuery.budget
    omega
  have hFirst6 := hFirst.trans (Nat.mul_le_mul_left 2000000000 h46)
  have hRecovery6 := hRecovery.trans (Nat.mul_le_mul_left 1000000000000 h56)
  have hy6 := hYz.trans h16
  have hb6 := hbitsz.trans h16
  change CanonicalRecoveryCallback.cost sentinel masks family selection initialBudget K W target ≤
    1000000000000000 * Z ^ 6
  unfold CanonicalRecoveryCallback.cost
  change 3 * target.length + 3 +
    CanonicalFirstQuery.allowance sentinel masks target family selection initialBudget K W + 1 +
    CanonicalRecoverQuery.budget sentinel masks target family bits K (W + family.length) +
    2 * bits.length + 2 * target.length + 6 ≤ 1000000000000000 * Z ^ 6
  omega

end Sudoku.CanonicalCallbackRuntime

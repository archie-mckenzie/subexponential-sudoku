import Sudoku.GreedyPreparationProgram
import Sudoku.GreedyAllFingerprintsExecution
import Sudoku.GreedyAllFingerprintsPolynomial

/-! Actual threshold preparation followed by the concrete all-fingerprint pass. -/
namespace Sudoku.OuterGreedyCore

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open GreedyAllFingerprintsProgram

abbrev Data := State 20 64
abbrev Code := Cmd 20 64

abbrev command : Code := .seq GreedyPreparationProgram.prepareThresholdWidth Native.command
abbrev program := compiled command 48 47

structure Ready {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data) : Prop where
  family : a.stacks 48 = GreedyRoundProgram.familyWire rows
  ground : a.stacks 51 = GreedyActiveProgram.mask ground
  ellBinary : BinaryArithmetic.toNat (a.stacks 42) = ell
  degreeBinary : BinaryArithmetic.toNat (a.stacks 43) = d
  ellUnary : (a.stacks 46).length = ell
  empty : ∀ j ∈ Native.completedScratch, a.stacks j = []
  source : a.stacks 61 = []
  output : a.stacks 47 = []

def coreAllowance (a : Data) : ℕ :=
  stackBits a.stacks + GreedyPreparationProgram.preparationBudget a + 1

def bound (m r ell d : ℕ) (a : Data) : ℕ :=
  GreedyPreparationProgram.preparationBudget a +
    GreedyAllFingerprintsExecution.budget m r (coreAllowance a) ell d + 1

private theorem prepared_empty {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a b : Data)
    (ha : Ready ground rows ell d a) (hb : GreedyPreparationProgram.Prepared a b) :
    ∀ j ∈ Native.completedScratch, b.stacks j = [] := by
  intro j hj
  by_cases hw : j ∈ GreedyUniformFallbackProgram.workStacks
  · exact hb.work j hw
  · have hj53 : j ≠ (53 : Fin 64) := by
      intro he; subst j
      exact (by decide : (53 : Fin 64) ∉ Native.completedScratch) hj
    have hj62 : j ≠ (62 : Fin 64) := by
      intro he; subst j
      exact (by decide : (62 : Fin 64) ∉ Native.completedScratch) hj
    have hj63 : j ≠ (63 : Fin 64) := by
      intro he; subst j
      exact (by decide : (63 : Fin 64) ∉ Native.completedScratch) hj
    have hframe : j ∉ GreedyPreparationProgram.thresholdWork := by
      simp [GreedyPreparationProgram.thresholdWork, hw, hj53, hj62, hj63]
    exact (hb.frame j hframe).trans (ha.empty j hj)

theorem command_eval {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d a) :
    ∃ time b, Eval command time a b ∧ time + 1 ≤ bound m rows.length ell d a ∧
      b.stacks 47 = GreedyAllFingerprintsCorrectness.outputWire ground rows ell d := by
  obtain ⟨tp, htp, mid, hp, hm⟩ := GreedyPreparationProgram.prepareThresholdWidth_eval a
  have hbits : stackBits mid.stacks ≤ coreAllowance a := by
    have hs := GreedyPreparationProgram.eval_live_le hp
    unfold coreAllowance
    omega
  have hready : GreedyAllFingerprintsCorrectness.Ready ground rows ell d
      (coreAllowance a) mid := by
    constructor
    · exact (hm.frame 48 (by decide)).trans ha.family
    · exact (hm.frame 51 (by decide)).trans ha.ground
    · simpa only [ha.ellBinary, ha.degreeBinary, Subexp.UnaryCompare.encode] using hm.threshold
    · simpa only [ha.ground, GreedyActiveProgram.mask_length] using hm.width
    · rw [hm.frame 46 (by decide)]
      exact ha.ellUnary
    · exact hm.temporary
    · exact prepared_empty ground rows ell d a mid ha hm
    · have hd := GreedyFingerprintStorage.decomposition mid
      omega
  obtain ⟨tg, b, htg, hg, _, _, hout⟩ := GreedyAllFingerprintsExecution.command_eval
    ground rows hn ell d (coreAllowance a) hsmall mid hready
    ((hm.frame 61 (by decide)).trans ha.source)
    ((hm.frame 47 (by decide)).trans ha.output)
  exact ⟨tp + tg, b, hp.seq hg, by unfold bound; omega, hout⟩

theorem program_trace {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (a : Data)
    (ha : Ready ground rows ell d a) :
    ∃ time, ∃ b : Data, Trace program time (a.withPC (some program.entry)) (b.withPC none) ∧
      time ≤ bound m rows.length ell d a ∧
      b.stacks 47 = GreedyAllFingerprintsCorrectness.outputWire ground rows ell d ∧
      stackBits b.stacks ≤ stackBits a.stacks + time := by
  obtain ⟨time, b, he, ht, hout⟩ := command_eval ground rows hn ell d hsmall a ha
  have trace := compiled_halt_trace he 48 47
  refine ⟨time + 1, b, trace, ht, hout, ?_⟩
  simpa only [dataBits, StructuredProgram.State.withPC] using trace_dataBits program trace

/-- The polynomial is uniform in the complete copied core data. External
context streams are neither read nor charged by this private source program. -/
theorem bound_le {m : ℕ} (ground : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (a : Data)
    (ha : Ready ground rows ell d a) (L : ℕ) (hL : stackBits a.stacks ≤ L) :
    bound m rows.length ell d a ≤ 10^110 * (L + m + rows.length + ell + ell*d + 2)^24 := by
  let X := L + m + rows.length + ell + ell*d + 2
  have hX : 0 < X := by dsimp [X]; omega
  have hLx : L ≤ X := by dsimp [X]; omega
  have hMx : m ≤ X := by dsimp [X]; omega
  have hRx : rows.length ≤ X := by dsimp [X]; omega
  have hEx : ell ≤ X := by dsimp [X]; omega
  have hTx : ell*d + 1 ≤ X := by dsimp [X]; omega
  have hX1 : 1 ≤ X := by omega
  have hX2 : X ≤ X^2 := Nat.le_self_pow (by decide : 2 ≠ 0) X
  have h2pos : 1 ≤ X^2 := hX1.trans hX2
  have hlen (i : Fin 64) : (a.stacks i).length ≤ L :=
    (GreedyPreparationProgram.stack_length_le a i).trans hL
  have hdirty : (GreedyPreparationProgram.thresholdWork.map
      (fun i => (a.stacks i).length)).sum ≤ 19 * L := by
    have hh := GreedyPreparationProgram.list_bits_le a
      GreedyPreparationProgram.thresholdWork L hL
    simpa [GreedyPreparationProgram.thresholdWork,
      GreedyUniformFallbackProgram.workStacks] using hh
  have hprep : GreedyPreparationProgram.preparationBudget a ≤ 2000 * X^2 := by
    have h42 := hlen 42
    have h43 := hlen 43
    have h51 := hlen 51
    have hsum : (a.stacks 42).length + (a.stacks 43).length + 1 ≤ 3*X := by omega
    have hsum2 : (a.stacks 42).length + (a.stacks 43).length + 2 ≤ 4*X := by omega
    have hp := Nat.pow_le_pow_left hsum 2
    have ht := Nat.mul_le_mul hTx hsum2
    unfold GreedyPreparationProgram.preparationBudget GreedyThresholdProgram.budget
    rw [ha.ellBinary, ha.degreeBinary]
    nlinarith
  have hD : coreAllowance a + m + rows.length + ell + ell*d + 1 ≤ 2010 * X^2 := by
    unfold coreAllowance
    omega
  have hg := GreedyAllFingerprintsPolynomial.budget_le m rows.length (coreAllowance a) ell d
  have hp := Nat.mul_le_mul_left (10^60) (Nat.pow_le_pow_left hD 12)
  have hn : (2010 : ℕ)^12 ≤ 10^40 := by norm_num
  have heq : 10^60 * (2010*X^2)^12 = 10^60 * 2010^12 * X^24 := by
    rw [mul_pow, ← pow_mul]
    exact (Nat.mul_assoc _ _ _).symm
  rw [heq] at hp
  have hgreedy : GreedyAllFingerprintsExecution.budget m rows.length (coreAllowance a) ell d + 1 ≤
      10^100 * X^24 := by
    calc
      _ ≤ 10^60 * (coreAllowance a + m + rows.length + ell + ell*d + 1)^12 := hg
      _ ≤ 10^60 * 2010^12 * X^24 := hp
      _ ≤ 10^60 * 10^40 * X^24 := by gcongr
      _ = 10^100 * X^24 := by norm_num
  have hpow : X^2 ≤ X^24 := Nat.pow_le_pow_right hX (by decide)
  change bound m rows.length ell d a ≤ 10^110 * X^24
  unfold bound
  omega

end Sudoku.OuterGreedyCore

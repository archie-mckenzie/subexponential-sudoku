import Sudoku.GreedySelectedController
import Sudoku.GreedyContainerEmitProgram

/-!
One complete selected-fingerprint execution: physical initialization, the
concrete greedy loop, final union, serialization and scratch erasure.
-/

namespace Sudoku.GreedySelectedDriverProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram GreedyRoundInvariant

abbrev initializedBound (B : ℕ) : ℕ := B + 10000 * (B + 1)

def selectedBudget (m rowCount liveBits threshold : ℕ) : ℕ :=
  10000 * (liveBits + 1) +
    m * (GreedyRoundBudget.roundBudget m rowCount (initializedBound liveBits) threshold + 2) + 3 +
    GreedyContainerEmitProgram.budget m rowCount (initializedBound liveBits)

theorem emitterBudget_le (m r B h : ℕ) :
    GreedyContainerEmitProgram.budget m r B ≤
      10^7 * GreedyRoundBudget.fourth m r B h := by
  have hp := (GreedyRoundBudget.phase_bounds m r B h).active
  have hb := GreedyRoundBudget.base_bounds m r B h
  have ha : GreedyRoundActivePhase.budget m r B ≤
      10^5 * GreedyRoundBudget.fourth m r B h := hp
  have h1 := hb.one
  have hm := hb.width
  have hB := hb.live
  unfold GreedyContainerEmitProgram.budget GreedyContainerEmitProgram.prefixBudget
  omega

/-- The linked finite driver has a fixed polynomial bit-time bound.  The
input dimensions, family length and threshold occur only as runtime data. -/
theorem selectedBudget_le (m r B h : ℕ) :
    selectedBudget m r B h ≤
      10^31 * (initializedBound B + m + r + h + 1)^5 := by
  let X := initializedBound B + m + r + h + 1
  have hX : 0 < X := by dsimp only [X]; omega
  have hm : m ≤ X := by dsimp only [X]; omega
  have h15 : 1 ≤ X^5 := by
    exact (by omega : 1 ≤ X).trans (Nat.le_self_pow (by decide : 5 ≠ 0) X)
  have h45 : X^4 ≤ X^5 := Nat.pow_le_pow_right hX (by decide)
  have hi : 10000 * (B + 1) ≤ X^5 := by
    have hix : 10000 * (B + 1) ≤ X := by dsimp only [X, initializedBound]; omega
    exact hix.trans (Nat.le_self_pow (by decide : 5 ≠ 0) X)
  have hr := (GreedyRoundBudget.phase_bounds m r (initializedBound B) h).total
  have h1 := (GreedyRoundBudget.base_bounds m r (initializedBound B) h).one
  change GreedyRoundBudget.roundBudget m r (initializedBound B) h ≤ 10^30 * X^4 at hr
  change 1 ≤ X^4 at h1
  have hr' : GreedyRoundBudget.roundBudget m r (initializedBound B) h + 2 ≤
      (10^30 + 2) * X^4 := by omega
  have hl := Nat.mul_le_mul hm hr'
  have hprod : X * ((10^30 + 2) * X^4) = (10^30 + 2) * X^5 := by ring
  rw [hprod] at hl
  have he := emitterBudget_le m r (initializedBound B) h
  change GreedyContainerEmitProgram.budget m r (initializedBound B) ≤ 10^7 * X^4 at he
  have he' := he.trans (Nat.mul_le_mul_left (10^7) h45)
  change selectedBudget m r B h ≤ 10^31 * X^5
  unfold selectedBudget
  omega

theorem append_finalization {n k : ℕ} {a b c : Data}
    (h : Eval (.seq GreedyAllFingerprintsProgram.Native.initializeCommand (.call controller)) n a b)
    (hf : Eval GreedyContainerEmitProgram.command k b c) :
    Eval GreedyAllFingerprintsProgram.Native.selectedDriver (n + k) a c := by
  have hfinal : Eval
      (.seq GreedyAllFingerprintsProgram.Native.emitContainer
        GreedyAllFingerprintsProgram.Native.finishFingerprint) k b c := by
    simpa only [GreedyContainerEmitProgram.command,
      GreedyContainerEmitProgram.emitContainer, GreedyContainerEmitProgram.unionCall,
      GreedyContainerEmitProgram.emitCall, GreedyContainerEmitProgram.unionStacks,
      GreedyContainerEmitProgram.emitStacks, GreedyContainerEmitProgram.source,
      GreedyContainerEmitProgram.output, GreedyContainerEmitProgram.finishFingerprint,
      GreedyContainerEmitProgram.completedScratch,
      GreedyAllFingerprintsProgram.Native.emitContainer,
      GreedyAllFingerprintsProgram.Native.unionCall,
      GreedyAllFingerprintsProgram.Native.emitCall,
      GreedyAllFingerprintsProgram.Native.unionStacks,
      GreedyAllFingerprintsProgram.Native.emitStacks,
      GreedyAllFingerprintsProgram.Native.Port.source,
      GreedyAllFingerprintsProgram.Native.Port.output,
      GreedyAllFingerprintsProgram.Native.finishFingerprint,
      GreedyAllFingerprintsProgram.Native.completedScratch,
      GreedyAllFingerprintsProgram.Native.inputScratch] using hf
  cases h with
  | @seq _ _ ni nc _ mid _ hi hc =>
    simpa only [GreedyAllFingerprintsProgram.Native.selectedDriver, Nat.add_assoc]
      using hi.seq (hc.seq hfinal)

theorem kept_of_not_completed (j : Fin 64)
    (hj : j ∉ GreedyContainerEmitProgram.completedScratch) :
    GreedySelectedController.Kept j := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    exact hj (List.mem_append_left _ (List.mem_append_left _ hm))
  · intro hh
    subst j
    exact hj (by decide)
  · intro hh
    subst j
    exact hj (by decide)
  · intro hh
    subst j
    exact hj (by decide)

/-- The selected driver has no abstract execution premise.  Its bound is
uniform in the fingerprint and available ground set, including the restricted
sets used by solution-recovery queries. -/
theorem selected_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (hn : rows.Nodup) (ell d : ℕ)
    (hsmall : ∀ row ∈ rows, row.card ≤ ell) (B : ℕ) (a : Data)
    (hf : a.stacks Port.family = familyWire rows)
    (hg : a.stacks Port.ground = GreedyActiveProgram.mask ground)
    (ht : a.stacks Port.target = GreedyActiveProgram.mask target)
    (hk : a.stacks Port.threshold = Subexp.UnaryCompare.encode (ell*d))
    (hw : a.stacks GreedyAllFingerprintsProgram.Native.Port.width = List.replicate m false)
    (hc : a.stacks Port.copyScratch = []) (hbits : stackBits a.stacks ≤ B) :
    ∃ t b, t ≤ selectedBudget m rows.length B (ell*d) ∧
      Eval GreedyAllFingerprintsProgram.Native.selectedDriver t a b ∧
      b.stacks GreedyAllFingerprintsProgram.Native.Port.output = true ::
        (Encoding.frame (GreedyActiveProgram.mask
          (GreedyContainers.container ground rows.toFinset ell d target)).reverse ++
            a.stacks GreedyAllFingerprintsProgram.Native.Port.output) ∧
      (∀ j ∈ GreedyAllFingerprintsProgram.Native.completedScratch, b.stacks j = []) ∧
      (∀ j, j ∉ GreedyAllFingerprintsProgram.Native.completedScratch →
        j ≠ GreedyAllFingerprintsProgram.Native.Port.output → b.stacks j = a.stacks j) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → j ≠ 18 → j ≠ 19 → b.regs j = a.regs j) := by
  obtain ⟨p, a₁, hp, he, hb, hfuel, hframe⟩ :=
    GreedySelectedController.initialized_controller_eval ground target rows hn ell d hsmall a
      hf hg ht hk hw hc
  have hi := GreedySelectedController.Initialization.time_le a hc
  have hi' : GreedyAllFingerprintsProgram.Native.initializeTime a ≤ 10000 * (B + 1) := by
    omega
  have hinit : stackBits a.stacks + GreedyAllFingerprintsProgram.Native.initializeTime a ≤
      initializedBound B := by
    dsimp only [initializedBound]
    omega
  have hB : stackBits a₁.stacks ≤ initializedBound B := hb.live.trans hinit
  have hr := GreedyRoundBudget.roundBudget_mono
    (m := m) (r := rows.length) (h := ell*d) hinit
  have hcard : ground.card ≤ m :=
    (Finset.card_le_univ ground).trans_eq (Fintype.card_fin m)
  have hmul := Nat.mul_le_mul hcard (Nat.add_le_add_right hr 2)
  have hp' : p ≤ 10000 * (B + 1) +
      m * (GreedyRoundBudget.roundBudget m rows.length (initializedBound B) (ell*d) + 2) + 3 := by
    omega
  obtain ⟨q, b, hq, hfinal, hout, hzero, hkeep, hregs, hcontrol⟩ :=
    GreedyContainerEmitProgram.command_eval ground target rows ell d
      (GreedyContainers.execute ground rows.toFinset ell d target).1
      (initializedBound B) a₁ hb.represented hB
  refine ⟨p + q, b, ?_, append_finalization he hfinal, ?_, hzero, ?_, hregs, ?_⟩
  · unfold selectedBudget
    omega
  · have ho := hframe.1 GreedyContainerEmitProgram.output
      (by unfold GreedySelectedController.Kept; decide)
    simpa only [GreedyContainers.container, ho] using hout
  · intro j hj hjo
    exact (hkeep j hj hjo).trans (hframe.1 j (kept_of_not_completed j hj))
  · intro j hj h18 h19
    exact (hcontrol j hj).trans (hframe.2 j hj h18 h19)

end Sudoku.GreedySelectedDriverProgram

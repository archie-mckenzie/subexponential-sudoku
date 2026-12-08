import Sudoku.GreedyRoundActivePhase
import Sudoku.GreedyRoundMaskPhases
import Sudoku.GreedyRoundInvariant

/-! Actual execution through the stopping test of a greedy round. -/

namespace Sudoku.GreedyRoundPreparation

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram GreedyRoundInvariant

abbrev command : Code := .seq buildActive (.seq buildIndices (.seq countActive testThreshold))

def activeBudget (m r B : ℕ) : ℕ := GreedyRoundActivePhase.budget m r B
def indexBudget (m r B : ℕ) : ℕ := 3400 * (B + activeBudget m r B + (m + 1)^2 + 1)
def countBudget (m r B : ℕ) : ℕ := 300 * (B + activeBudget m r B + indexBudget m r B + m + 1)
def thresholdBudget (m ell d : ℕ) : ℕ := 7 * (ell * d) + 4 * m + 13
def budget (m r ell d B : ℕ) : ℕ :=
  activeBudget m r B + indexBudget m r B + countBudget m r B + thresholdBudget m ell d

/-- All preparatory operations and the continuation test execute in a single
fixed command. Their cost includes each physical copy and cleanup. -/
theorem prepare_eval {m : ℕ} (ground target : Finset (Fin m))
    (rows : List (Finset (Fin m))) (ell d : ℕ) (st : GreedyContainers.State (Fin m))
    (a : Data) (ha : Represents ground target rows ell d st a) :
    let active := GreedyContainers.active ground rows.toFinset st
    ∃ n b, n ≤ budget m rows.length ell d (stackBits a.stacks) ∧
      Eval command n a b ∧ b.regs 3 = decide (ell * d < active.card) ∧
      b.stacks Port.active = GreedyActiveIndexSemantics.mask active ∧
      b.stacks Port.vertices = GreedySelectVertexProgram.vertexWire
        (GreedyActiveIndexSemantics.candidates active) ∧
      (∀ j : Fin 64, 16 ≤ j.val → j ≠ Port.active → j ≠ Port.vertices →
        j ≠ Port.count → b.stacks j = a.stacks j) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  dsimp only
  let active := GreedyContainers.active ground rows.toFinset st
  obtain ⟨n₁, a₁, hn₁, he₁, hmask₁, hframe₁, hw₁, hr₁, hcontrol₁⟩ :=
    GreedyRoundActivePhase.buildActive_eval ground target rows ell d st a ha
  rcases ha with ⟨hfamily, haccepted, hrejected, hground, htarget, hthreshold, hempty, hcopy, hregs⟩
  have hv₁ : a₁.stacks Port.vertices = [] :=
    (hframe₁ Port.vertices (by decide) (by decide)).trans (hempty Port.vertices (by decide))
  have hc₁ : a₁.stacks Port.copyScratch = [] :=
    (hframe₁ Port.copyScratch (by decide) (by decide)).trans hcopy
  obtain ⟨n₂, hn₂, he₂, hv₂⟩ := buildIndices_eval active a₁ hmask₁ hv₁ hc₁
    (fun j hj => hw₁ j ((mem_workStacks j).mpr hj))
    (fun j hj => hr₁ j ((mem_workRegisters j).mpr hj))
  let a₂ := indicesResult active a₁
  change Eval buildIndices n₂ a₁ a₂ at he₂
  have hmask₂ : a₂.stacks Port.active = GreedyActiveIndexSemantics.mask active :=
    (indicesResult_high active a₁ Port.active (by decide) (by decide)).trans hmask₁
  have hout₂ : a₂.stacks Port.count = [] :=
    (indicesResult_high active a₁ Port.count (by decide) (by decide)).trans
      ((hframe₁ Port.count (by decide) (by decide)).trans (hempty Port.count (by decide)))
  have hc₂ : a₂.stacks Port.copyScratch = [] :=
    (indicesResult_high active a₁ Port.copyScratch (by decide) (by decide)).trans hc₁
  obtain ⟨n₃, hn₃, he₃, hc₃⟩ := countActive_eval active a₂ hmask₂ hout₂ hc₂
    (fun j hj => (indicesResult_work active a₁).1 j ((mem_workStacks j).mpr hj))
    (fun j hj => (indicesResult_work active a₁).2 j ((mem_workRegisters j).mpr hj))
  let a₃ := countResult active a₂
  change Eval countActive n₃ a₂ a₃ at he₃
  have hthreshold₃ : a₃.stacks Port.threshold = Subexp.UnaryCompare.encode (ell * d) :=
    (countResult_high active a₂ Port.threshold (by decide) (by decide)).trans
      ((indicesResult_high active a₁ Port.threshold (by decide) (by decide)).trans
        ((hframe₁ Port.threshold (by decide) (by decide)).trans hthreshold))
  have hcopy₃ : a₃.stacks Port.copyScratch = [] :=
    (countResult_high active a₂ Port.copyScratch (by decide) (by decide)).trans hc₂
  obtain ⟨n₄, b, hn₄, he₄, hguard, hframe₄, hcontrol₄⟩ :=
    testThreshold_eval active.card ell d a₃ hc₃ hthreshold₃
      ((countResult_work active a₂).1 0 (by decide)) hcopy₃
  have hbits₁ := eval_bits_le he₁
  have hbits₂ := eval_bits_le he₂
  have hn₂' : n₂ ≤ indexBudget m rows.length (stackBits a.stacks) := by
    unfold indexBudget activeBudget
    omega
  have hn₃' : n₃ ≤ countBudget m rows.length (stackBits a.stacks) := by
    unfold countBudget activeBudget
    omega
  have hcard : active.card ≤ m := (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
  have hn₄' : n₄ ≤ thresholdBudget m ell d := by
    unfold thresholdBudget
    omega
  refine ⟨_, b, ?_, he₁.seq (he₂.seq (he₃.seq he₄)), hguard, ?_, ?_, ?_, ?_⟩
  · unfold budget activeBudget
    omega
  · exact (hframe₄ Port.active (by decide) (by decide)).trans
      ((countResult_high active a₂ Port.active (by decide) (by decide)).trans hmask₂)
  · exact (hframe₄ Port.vertices (by decide) (by decide)).trans
      ((countResult_high active a₂ Port.vertices (by decide) (by decide)).trans hv₂)
  · intro j hj hja hjv hjc
    exact (hframe₄ j hj hjc).trans
      ((countResult_high active a₂ j hj hjc).trans
        ((indicesResult_high active a₁ j hj hjv).trans (hframe₁ j hj hja)))
  · intro j hj
    exact (hcontrol₄ j hj).trans
      ((countResult_control active a₂ j hj).trans
        ((indicesResult_control active a₁ j hj).trans (hcontrol₁ j hj)))

end Sudoku.GreedyRoundPreparation

import Sudoku.GreedyRoundResetPhase
import Sudoku.GreedyRoundMaskPhases
import Sudoku.GreedyRoundPoolPhase
import Sudoku.GreedyRoundScorePhase
import Sudoku.GreedyRoundSelectPhase
import Sudoku.GreedyRoundUpdatePhase
import Sudoku.GreedyRoundBudget

/-! Actual query branch of a greedy round, through final physical cleanup. -/

namespace Sudoku.GreedyRoundQuery

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open GreedyRoundProgram GreedyRoundInvariant

abbrev command : Code := .seq queryRound finishRound

def chosen {m : ℕ} (rows : List (Finset (Fin m))) (st : GreedyContainers.State (Fin m))
    (v : Fin m) (tail : List (Fin m)) : Fin m :=
  GreedyContainers.query (v :: tail).toFinset (GreedyRoundRepresentations.selected rows st).toFinset
    (by simp)

def next {m : ℕ} (rows : List (Finset (Fin m))) (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (tail : List (Fin m)) : GreedyContainers.State (Fin m) :=
  if chosen rows st v tail ∈ target then GreedyContainers.accept st (chosen rows st v tail)
  else GreedyContainers.reject st (chosen rows st v tail)

/-- The full true branch obtains its query from the physically constructed
degree table and updates the persistent masks before erasing all buffers. -/
theorem query_eval {m : ℕ} (rows : List (Finset (Fin m))) (hn : rows.Nodup)
    (st : GreedyContainers.State (Fin m)) (target : Finset (Fin m))
    (v : Fin m) (tail : List (Fin m)) (hsorted : (v :: tail).Pairwise (· ≤ ·))
    (hcount : (v :: tail).length ≤ m) (a : Data)
    (hfamily : a.stacks Port.family = familyWire rows)
    (hA : a.stacks Port.accepted = GreedyActiveProgram.mask st.accepted)
    (hR : a.stacks Port.rejected = GreedyActiveProgram.mask st.rejected)
    (hT : a.stacks Port.target = GreedyActiveProgram.mask target)
    (hvertices : a.stacks Port.vertices = GreedySelectVertexProgram.vertexWire (v :: tail))
    (hpool : a.stacks Port.pool = []) (hscores : a.stacks Port.scores = [])
    (hquery : a.stacks Port.query = []) (hcopy : a.stacks Port.copyScratch = []) :
    ∃ n b, n ≤ GreedyRoundBudget.queryBudget m rows.length (stackBits a.stacks) ∧
      Eval command n a b ∧
      b.stacks Port.accepted = GreedyActiveProgram.mask (next rows st target v tail).accepted ∧
      b.stacks Port.rejected = GreedyActiveProgram.mask (next rows st target v tail).rejected ∧
      (∀ j, j ∉ workStacks ++ roundBuffers → j ≠ Port.accepted → j ≠ Port.rejected →
        b.stacks j = a.stacks j) ∧
      (∀ j ∈ workStacks ++ roundBuffers, b.stacks j = []) ∧
      (∀ j ∈ workRegisters, b.regs j = false) ∧
      (∀ j : Fin 20, 10 ≤ j.val → b.regs j = a.regs j) := by
  let members := GreedyRoundRepresentations.selected rows st
  let vertices := v :: tail
  obtain ⟨c, a₀, hc, he₀, hw₀, hr₀, hf₀, hctrl₀, hbits₀⟩ :=
    GreedyRoundResetPhase.clearWork_eval a
  obtain ⟨p, a₁, hp, he₁, hpool₁, hf₁, hw₁, hr₁, hctrl₁⟩ :=
    GreedyRoundPoolPhase.buildPool_eval rows st a₀
      ((hf₀ Port.family (by decide)).trans hfamily)
      ((hf₀ Port.accepted (by decide)).trans hA)
      ((hf₀ Port.rejected (by decide)).trans hR)
      ((hf₀ Port.pool (by decide)).trans hpool) hw₀
      ((hf₀ Port.copyScratch (by decide)).trans hcopy)
  have hv₁ : a₁.stacks Port.vertices = GreedySelectVertexProgram.vertexWire vertices :=
    (hf₁ Port.vertices (by decide) (by decide)).trans
      ((hf₀ Port.vertices (by decide)).trans hvertices)
  have hs₁ : a₁.stacks Port.scores = [] :=
    (hf₁ Port.scores (by decide) (by decide)).trans
      ((hf₀ Port.scores (by decide)).trans hscores)
  have hcp₁ : a₁.stacks Port.copyScratch = [] :=
    (hf₁ Port.copyScratch (by decide) (by decide)).trans
      ((hf₀ Port.copyScratch (by decide)).trans hcopy)
  obtain ⟨s, a₂, hs, he₂, hscores₂, hf₂, hw₂, hr₂, hctrl₂⟩ :=
    GreedyRoundScorePhase.buildScores_eval members
      (GreedyRoundRepresentations.selected_nodup rows st hn) vertices a₁
      hpool₁ hv₁ hs₁ hw₁ hr₁ hcp₁
  have hv₂ : a₂.stacks Port.vertices = GreedySelectVertexProgram.vertexWire vertices :=
    (hf₂ Port.vertices (by decide) (by decide)).trans hv₁
  have hq₂ : a₂.stacks Port.query = [] :=
    (hf₂ Port.query (by decide) (by decide)).trans
      ((hf₁ Port.query (by decide) (by decide)).trans ((hf₀ Port.query (by decide)).trans hquery))
  obtain ⟨q, a₃, hq, he₃, hquery₃, hf₃, hw₃, hr₃, hctrl₃⟩ :=
    GreedyRoundSelectPhase.selectPhase_eval members.toFinset v tail hsorted a₂
      hscores₂ hv₂ hq₂ hw₂ hr₂
  have hstate₃ (j : Fin 64) (hj : j ∈ [Port.accepted, Port.rejected, Port.target]) :
      a₃.stacks j = a.stacks j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;>
      exact (hf₃ _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hf₂ _ (by decide) (by decide)).trans
          ((hf₁ _ (by decide) (by decide)).trans (hf₀ _ (by decide))))
  have hid : (a₃.stacks Port.query).length = (chosen rows st v tail).val := by
    rw [hquery₃, Subexp.UnaryCompare.encode_length]
    rfl
  obtain ⟨u, b, hu, he₄, hAout, hRout, hf₄, hw₄, hr₄, hctrl₄⟩ :=
    GreedyRoundUpdatePhase.updatePhase_eval st target (chosen rows st v tail) a₃ hid
      ((hstate₃ Port.accepted (by simp)).trans hA)
      ((hstate₃ Port.rejected (by simp)).trans hR)
      ((hstate₃ Port.target (by simp)).trans hT)
      (fun j hj => hw₃ j (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> decide))
  have hbits₁ := eval_bits_le he₁
  have hbits₂ := eval_bits_le he₂
  have hbits₃ := eval_bits_le he₃
  have hrows : members.length ≤ rows.length := GreedyRoundRepresentations.selected_length_le rows st
  have hcard : members.toFinset.card ≤ rows.length := GreedyRoundRepresentations.selected_card_le rows st
  have hfamilyBits : (familyWire rows).length = GreedyRoundBudget.familyBits m rows.length := by
    simpa [GreedyRoundBudget.familyBits] using familyWire_length rows
  have hvertexBits : (GreedySelectVertexProgram.vertexWire vertices).length ≤
      GreedyRoundBudget.vertexBits m := by
    apply (GreedySelectVertexProgram.vertexWire_length_le vertices).trans
    unfold GreedyRoundBudget.vertexBits
    gcongr
  have hscoreBits : (GreedyContainerProgram.preparedInput members.toFinset vertices).length ≤
      GreedyRoundBudget.scoreBits m rows.length := by
    apply (GreedySelectionBounds.preparedInput_length_le members.toFinset vertices).trans
    unfold GreedyRoundBudget.scoreBits
    gcongr
  have hc' : c ≤ GreedyRoundBudget.clearCost (stackBits a.stacks) := hc
  have hp' : p ≤ GreedyRoundBudget.poolBudget m rows.length (stackBits a.stacks) := by
    apply hp.trans
    rw [hfamilyBits]
    unfold GreedyRoundPoolPhase.budget GreedyRoundBudget.poolBudget GreedyRoundBudget.poolCost
      GreedyRoundBudget.poolLive GreedyRoundBudget.clearCost GreedyRoundBudget.invoke16
      GreedyRoundFrame.invokeBudget
    omega
  have hs' : s ≤ GreedyRoundBudget.scoreBudget m rows.length (stackBits a.stacks) := by
    apply hs.trans
    change GreedyRoundBudget.scoreCost m members.length vertices.length
      (GreedySelectVertexProgram.vertexWire vertices).length (stackBits a₁.stacks) ≤ _
    apply GreedyRoundBudget.scoreCost_mono hrows hcount hvertexBits
    unfold GreedyRoundBudget.scoreLive GreedyRoundBudget.poolLive GreedyRoundBudget.clearCost
    omega
  have hq' : q ≤ GreedyRoundBudget.selectBudget m rows.length (stackBits a.stacks) := by
    apply hq.trans
    change GreedyRoundBudget.selectCost
      (GreedyContainerProgram.preparedInput members.toFinset vertices).length
      (GreedySelectVertexProgram.vertexWire vertices).length (stackBits a₂.stacks) ≤ _
    apply GreedyRoundBudget.selectCost_mono hscoreBits hvertexBits
    unfold GreedyRoundBudget.selectLive GreedyRoundBudget.scoreLive
      GreedyRoundBudget.poolLive GreedyRoundBudget.clearCost
    omega
  have hu' : u ≤ GreedyRoundBudget.updateBudget m rows.length (stackBits a.stacks) := by
    apply hu.trans
    change GreedyRoundBudget.updateCost m (stackBits a₃.stacks) ≤ _
    apply GreedyRoundBudget.updateCost_mono
    unfold GreedyRoundBudget.updateLive GreedyRoundBudget.selectLive GreedyRoundBudget.scoreLive
      GreedyRoundBudget.poolLive GreedyRoundBudget.clearCost
    omega
  cases he₃ with
  | @seq _ _ nq nc _ mid _ hselect hclean =>
    cases he₄ with
    | @seq _ _ nu nf _ upd _ hupdate hfinish =>
      have hrun := (he₀.seq (he₁.seq (he₂.seq (hselect.seq (hclean.seq hupdate))))).seq hfinish
      refine ⟨_, b, ?_, hrun, hAout, hRout, ?_, hw₄, hr₄, ?_⟩
      · unfold GreedyRoundBudget.queryBudget
        omega
      · intro j hj hja hjr
        have hjlow : 16 ≤ j.val := by
          by_contra hh
          exact hj (List.mem_append_left _ ((mem_workStacks j).mpr (by omega)))
        have hpoolne : j ≠ Port.pool := by intro he; subst j; exact hj (by decide)
        have hscoresne : j ≠ Port.scores := by intro he; subst j; exact hj (by decide)
        have hqueryne : j ≠ Port.query := by intro he; subst j; exact hj (by decide)
        have hverticesne : j ≠ Port.vertices := by intro he; subst j; exact hj (by decide)
        exact (hf₄ j hj hja hjr).trans ((hf₃ j hjlow hqueryne hscoresne hverticesne).trans
          ((hf₂ j hjlow hscoresne).trans ((hf₁ j hjlow hpoolne).trans (hf₀ j hjlow))))
      · intro j hj
        exact (hctrl₄ j hj).trans ((hctrl₃ j hj).trans
          ((hctrl₂ j hj).trans ((hctrl₁ j hj).trans (hctrl₀ j hj))))

end Sudoku.GreedyRoundQuery

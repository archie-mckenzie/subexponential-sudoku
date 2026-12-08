import Sudoku.GreedyQueryUpdateProgram
import Sudoku.GreedyQueryUpdateSemantics

/-!
The actual selected-vertex bit program implements the exact branch taken by
the mathematical greedy container procedure. Its fixed control has a linear
bound in the number of ground elements, uniformly over states and targets.
-/

namespace Sudoku.GreedyQueryUpdateProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram
open GreedyQueryUpdateSemantics

theorem update_state_eval {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (q : List Bool) (hq : q.length = v.val)
    (regs : Fin 5 → Bool) :
    let next := if v ∈ target then GreedyContainers.accept st v
      else GreedyContainers.reject st v
    ∃ e : Fin 5 → Bool,
      StructuredCalls.Eval (.call program) (21 * v.val + 20)
        ⟨regs, ![q, mask st.accepted, mask st.rejected, mask target, [], [], [], []]⟩
        ⟨e, ![q, mask next.accepted, mask next.rejected, mask target, [], [], [], []]⟩ := by
  dsimp only
  have hA : ((mask st.accepted).take v.val).length = q.length :=
    (prefix_length st.accepted v).trans hq.symm
  have hR : ((mask st.rejected).take v.val).length = q.length :=
    (prefix_length st.rejected v).trans hq.symm
  have hT : ((mask target).take v.val).length = q.length :=
    (prefix_length target v).trans hq.symm
  obtain ⟨e, he⟩ := update_eval q
    ((mask st.accepted).take v.val) ((mask st.rejected).take v.val)
    ((mask target).take v.val) ((mask st.accepted).drop (v.val + 1))
    ((mask st.rejected).drop (v.val + 1)) ((mask target).drop (v.val + 1))
    (decide (v ∈ st.accepted)) (decide (v ∈ st.rejected)) (decide (v ∈ target))
    regs hA hR hT
  rw [hq, ← mask_split st.accepted v, ← mask_split st.rejected v,
    ← mask_split target v, accepted_prefix, rejected_prefix] at he
  refine ⟨e, ?_⟩
  by_cases hv : v ∈ target <;>
    simpa [hv, GreedyContainers.accept, GreedyContainers.reject] using he

/-- The bound depends only on ground width, uniformly over every recovery
query, target, accepted set, rejected set and index word. -/
theorem update_state_uniform {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (q : List Bool) (hq : q.length = v.val)
    (regs : Fin 5 → Bool) :
    let next := if v ∈ target then GreedyContainers.accept st v
      else GreedyContainers.reject st v
    ∃ e : Fin 5 → Bool,
      BitProgram.RunsIn program (21 * m)
        (cfg 0 regs q (mask st.accepted) (mask st.rejected) (mask target) [] [] [] [])
        ⟨none, e, ![q, mask next.accepted, mask next.rejected, mask target,
          [], [], [], []]⟩ := by
  dsimp only
  obtain ⟨e, he⟩ := update_state_eval st target v q hq regs
  cases he with
  | call p ht =>
    refine ⟨e, ⟨21 * v.val + 20, ?_, ht⟩⟩
    have := v.isLt
    omega

theorem update_state_primitive {m : ℕ} (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (v : Fin m) (q : List Bool) (hq : q.length = v.val)
    (regs : Fin 5 → Bool) :
    let next := if v ∈ target then GreedyContainers.accept st v
      else GreedyContainers.reject st v
    ∃ e : Fin 5 → Bool,
      Computation.RunsIn (primitive program).step
        (primitiveOverhead program * (21 * m))
        (primitiveCfg program
          (cfg 0 regs q (mask st.accepted) (mask st.rejected) (mask target) [] [] [] []))
        (primitiveCfg program
          ⟨none, e, ![q, mask next.accepted, mask next.rejected, mask target,
            [], [], [], []]⟩) := by
  dsimp only
  obtain ⟨e, he⟩ := update_state_uniform st target v q hq regs
  exact ⟨e, primitive_execution program he⟩

end Sudoku.GreedyQueryUpdateProgram

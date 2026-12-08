import Sudoku.GreedyContainers
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

/-!
The standard head-index incidence mask represents the accepted and rejected
sets. Updating one bit by the target-membership answer is exactly the finite
set update used by the greedy container procedure.
-/

namespace Sudoku.GreedyQueryUpdateSemantics

variable {m : ℕ}

def mask (s : Finset (Fin m)) : List Bool :=
  List.ofFn (fun i => decide (i ∈ s))

@[simp] theorem mask_length (s : Finset (Fin m)) : (mask s).length = m := by
  simp [mask]

theorem mask_split (s : Finset (Fin m)) (q : Fin m) :
    mask s = (mask s).take q.val ++ decide (q ∈ s) :: (mask s).drop (q.val + 1) := by
  have hq : q.val < (mask s).length := by simpa using q.isLt
  calc
    mask s = (mask s).take q.val ++ (mask s).drop q.val :=
      (List.take_append_drop q.val (mask s)).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hq]; simp [mask]

@[simp] theorem prefix_length (s : Finset (Fin m)) (q : Fin m) :
    ((mask s).take q.val).length = q.val := by
  simp [List.length_take, Nat.min_eq_left q.isLt.le]

/-- The bit-or update represents conditional insertion without changing
any other coordinate. -/
theorem mask_set_or (s : Finset (Fin m)) (q : Fin m) (answer : Bool) :
    (mask s).set q.val (decide (q ∈ s) || answer) =
      mask (if answer then insert q s else s) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have him : i < m := by simpa using hi
  by_cases h : q.val = i
  · subst i
    cases answer <;> simp [mask]
  · have hfin : (⟨i, him⟩ : Fin m) ≠ q := by
      intro he
      exact h (congrArg Fin.val he).symm
    cases answer <;> simp [mask, List.getElem_set, h, Ne.symm h, hfin]

/-- This form matches the prefix save-and-restore machine directly. -/
theorem prefix_or (s : Finset (Fin m)) (q : Fin m) (answer : Bool) :
    (mask s).take q.val ++ (decide (q ∈ s) || answer) ::
        (mask s).drop (q.val + 1) =
      mask (if answer then insert q s else s) := by
  have hq : q.val < (mask s).length := by simpa using q.isLt
  have h := mask_set_or s q answer
  simpa only [List.set_eq_take_append_cons_drop, hq, ↓reduceIte] using h

theorem accepted_prefix (accepted target : Finset (Fin m)) (q : Fin m) :
    (mask accepted).take q.val ++ (decide (q ∈ accepted) || decide (q ∈ target)) ::
        (mask accepted).drop (q.val + 1) =
      mask (if q ∈ target then insert q accepted else accepted) := by
  simpa using prefix_or accepted q (decide (q ∈ target))

theorem rejected_prefix (rejected target : Finset (Fin m)) (q : Fin m) :
    (mask rejected).take q.val ++ (decide (q ∈ rejected) || !decide (q ∈ target)) ::
        (mask rejected).drop (q.val + 1) =
      mask (if q ∈ target then rejected else insert q rejected) := by
  have h := prefix_or rejected q (!decide (q ∈ target))
  by_cases hq : q ∈ target <;> simpa [hq] using h

/-- The two machine outputs are the masks of the same accept/reject branch
as the mathematical greedy construction. No consistency premise is needed. -/
theorem update_masks (st : GreedyContainers.State (Fin m))
    (target : Finset (Fin m)) (q : Fin m) :
    let next := if q ∈ target then GreedyContainers.accept st q
      else GreedyContainers.reject st q
    ((mask st.accepted).take q.val ++
        (decide (q ∈ st.accepted) || decide (q ∈ target)) ::
          (mask st.accepted).drop (q.val + 1),
      (mask st.rejected).take q.val ++
        (decide (q ∈ st.rejected) || !decide (q ∈ target)) ::
          (mask st.rejected).drop (q.val + 1)) =
        (mask next.accepted, mask next.rejected) := by
  rw [accepted_prefix, rejected_prefix]
  by_cases hq : q ∈ target <;>
    simp [hq, GreedyContainers.accept, GreedyContainers.reject]

end Sudoku.GreedyQueryUpdateSemantics

import Sudoku.Offset.OffsetTreeDefs

namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} (t : Tree ι)

@[simp] theorem stack_nil : stackBits [] = [] := rfl

@[simp] theorem stack_cons (a : Bits) (s : List Bits) :
    stackBits (a :: s) = pair a (stackBits s) := by
  simp [stackBits,pair]

@[simp] theorem prefix_zero (i : ι) : t.prefixVals i 0 = [] := by
  simp [prefixVals]

@[simp] theorem prefix_full (i : ι) :
    t.prefixVals i (t.arity i) = vec (t.arity i) (fun j => t.val (t.child i j)) := by
  rw [prefixVals, List.take_of_length_le (by simp)]
  rfl

theorem prefix_next (i : ι) (j : Fin (t.arity i)) :
    t.prefixVals i (j.val+1) = t.prefixVals i j.val ++ pair (t.val (t.child i j)) [] := by
  have h : j.val < (List.finRange (t.arity i)).length := by simp
  simp only [prefixVals,List.take_succ_eq_append_getElem h,List.getElem_finRange,
    List.flatMap_append,List.flatMap_singleton]
  rfl

/-- A bound on each local transition. Time to copy the two loop states
is paid by the surrounding trace. -/
def Moves (c : Code) (d : ℕ) : Prop :=
  (∀ i (j : Fin (t.arity i)) s, ∃ n,
    Run c (t.enter i j.val s).tail (t.enter (t.child i j) 0 (t.frame i j.val :: s)) n ∧
      n ≤ (t.budget i + (stackBits s).length + 2)^d) ∧
  (∀ i s, ∃ n, Run c (t.enter i (t.arity i) s).tail (resume (t.val i) s) n ∧
      n ≤ (t.budget i + (stackBits s).length + 2)^d) ∧
  (∀ i (j : Fin (t.arity i)) s, ∃ n,
    Run c (resume (t.val (t.child i j)) (t.frame i j.val :: s)).tail (t.enter i (j.val+1) s) n ∧
      n ≤ (t.budget i + (stackBits s).length + 2)^d)

end Sudoku.Frontier.Offset.Tree

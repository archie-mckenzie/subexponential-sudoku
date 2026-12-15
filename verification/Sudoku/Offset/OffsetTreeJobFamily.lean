import Sudoku.Offset.OffsetTreeJobBase
import Sudoku.Offset.OffsetTree

/-! Even when a mathematical description of a node contains types, a
small index set suffices to describe a family of runs. Start with the
given input index and a list of child indices in reverse order. These
paths occur only in the proof and need no tape allocation. -/
namespace Sudoku.Frontier.Offset.Tree
universe u
variable {α : Type u} {ι : Type}

private def visit (t : Family α) (r : α) : List ℕ → α
  | [] => r
  | j :: s =>
    let p := visit t r s
    if h : j < t.arity p then t.child p ⟨j,h⟩ else p

private def node (t : Family α) (a : ι → α) (x : ι × List ℕ) :=
  visit t (a x.1) x.2

private def push (t : Family α) (a : ι → α) (x : ι × List ℕ)
    (j : Fin (t.arity (node t a x))) : ι × List ℕ :=
  (x.1,j.val :: x.2)

private theorem node_push (t : Family α) (a : ι → α) (x : ι × List ℕ)
    (j : Fin (t.arity (node t a x))) :
    node t a (push t a x j) = t.child (node t a x) j := by
  change visit t (a x.1) (j.val :: x.2) = _
  rw [visit]
  change (if h : j.val < t.arity (node t a x) then
    t.child (node t a x) ⟨j.val,h⟩ else node t a x) = _
  rw [dite_eq_left j.isLt]

private def paths (t : Family α) (a : ι → α) : Tree (ι × List ℕ) where
  arity := t.arity ∘ node t a
  child := push t a
  budget := t.budget ∘ node t a
  work := t.work ∘ node t a
  arg := t.arg ∘ node t a
  val := t.val ∘ node t a
  bound x := by
    simp only [Function.comp_apply,node_push]
    exact t.bound _
  same x j := by
    simp only [Function.comp_apply,node_push]
    exact t.same _ _

theorem Uniform.fast {α : Type u} {t : Family α} (h : Uniform t) {ι : Type} (a : ι → α) :
    Fast (t.budget ∘ a) (t.arg ∘ a) (t.val ∘ a) := by
  have all : Fast (t.budget ∘ node t a) (t.arg ∘ node t a) (t.val ∘ node t a) := by
    refine (paths t a).fast (h.work _) (h.result _) (h.arity _) ?_ ?_
    · apply (h.child (node t a)).congr
      intro j
      exact congrArg t.arg (node_push t a j.1 j.2).symm
    · have e (x : ι × List ℕ) : (fun j => (paths t a).val ((paths t a).child x j)) =
          fun j => t.val (t.child (node t a x) j) := by
        funext j
        exact congrArg t.val (node_push t a x j)
      simp_rw [e]
      exact h.finish (node t a)
  exact all.reindex (fun i => (i, []))

end Sudoku.Frontier.Offset.Tree

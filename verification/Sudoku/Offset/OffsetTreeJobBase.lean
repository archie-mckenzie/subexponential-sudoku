import Sudoku.Offset.OffsetTreeDefs
namespace Sudoku.Frontier.Offset.Tree
universe u

/-- The mathematical descriptions of nodes may quantify over types. -/
structure Family (α : Type u) where
  arity : α → ℕ
  child : ∀ i, Fin (arity i) → α
  work : α → ℕ
  bound : ∀ i, 1 + ∑ j, work (child i j) ≤ work i
  budget : α → ℕ
  same : ∀ i j, budget (child i j) = budget i
  arg : α → Bits
  val : α → Bits

structure Uniform {α : Type u} (t : Family α) : Prop where
  work : ∀ {ι : Type} (a : ι → α), Small (t.budget ∘ a) (t.work ∘ a)
  result : ∀ {ι : Type} (a : ι → α), Small (t.budget ∘ a) (fun i => (t.val (a i)).length)
  arity : ∀ {ι : Type} (a : ι → α),
    Fast (t.budget ∘ a) (t.arg ∘ a) (fun i => unary (t.arity (a i)))
  child : ∀ {ι : Type} (a : ι → α),
    Fast (fun j : Σ i, Fin (t.arity (a i)) => t.budget (a j.1))
      (fun j => pair (t.arg (a j.1)) (unary j.2.val))
      (fun j => t.arg (t.child (a j.1) j.2))
  finish : ∀ {ι : Type} (a : ι → α),
    Fast (t.budget ∘ a)
      (fun i => pair (t.arg (a i)) (vec (t.arity (a i)) fun j => t.val (t.child (a i) j)))
      (t.val ∘ a)

end Sudoku.Frontier.Offset.Tree

import Sudoku.Offset.OffsetTreeJobDescent
import Sudoku.Offset.OffsetTreeJobFamily

namespace Sudoku.Frontier.Offset.Tree.Descent
universe u
variable {X : ℕ → ℕ → Type u} {d : Descent X} (h : d.Local)
variable {ι : Type}

namespace Local
include h

theorem split (a : ι → Node X) (x y : Node X → Bits)
    (read : Fast (d.family.budget ∘ a) (x ∘ a) (d.family.arg ∘ a))
    (leaf : ∀ {β : Type} {v : β → ℕ} (z : ∀ i, X 0 (v i)),
      let b : β → Node X := fun i => ⟨0,v i,z i⟩
      Fast (d.family.budget ∘ b) (x ∘ b) (y ∘ b))
    (step : ∀ {β : Type} {s v : β → ℕ} (z : ∀ i, X (s i+1) (v i+1)),
      let b : β → Node X := fun i => ⟨s i+1,v i+1,z i⟩
      Fast (d.family.budget ∘ b) (x ∘ b) (y ∘ b)) :
    Fast (d.family.budget ∘ a) (x ∘ a) (y ∘ a) := by
  have remaining : Fast (d.family.budget ∘ a) (x ∘ a) (fun i => unary (a i).1) :=
    read.trans (h.remaining fun i => (a i).2.2)
  apply (remaining.natEq (Fast.const read.1 (unary 0))).test
  · let I := {i : ι // decide ((a i).1 = 0) = true}
    let b := fun i : I => a i.val
    obtain ⟨v,z,eq⟩ := outer b (fun i => of_decide_eq_true i.property)
    change Fast (d.family.budget ∘ b) (x ∘ b) (y ∘ b)
    rw [eq]
    exact leaf z
  · let I := {i : ι // decide ((a i).1 = 0) = false}
    let b := fun i : I => a i.val
    obtain ⟨s,v,z,eq⟩ := d.inner b (fun i => of_decide_eq_false i.property)
    change Fast (d.family.budget ∘ b) (x ∘ b) (y ∘ b)
    rw [eq]
    exact step z

theorem arguments (a : ι → Node X) :
    Small (d.family.budget ∘ a) (fun i => (d.family.arg (a i)).length) :=
  (h.remaining fun i => (a i).2.2).1

theorem results (a : ι → Node X) :
    Small (d.family.budget ∘ a) (fun i => (d.family.val (a i)).length) :=
  h.size fun i => (a i).2.2

theorem count_fast (a : ι → Node X) :
    Fast (d.family.budget ∘ a) (d.family.arg ∘ a) (fun i => unary (d.family.arity (a i))) := by
  apply h.split a d.family.arg (fun n => unary (d.family.arity n)) (Fast.refl (h.arguments a))
  · intro β v z b
    exact Fast.const (h.arguments b) (unary 0)
  · intro β s v z _
    exact h.arity z

theorem child_fast_inner (a : ι → Node X) (pos : ∀ i, (a i).1 ≠ 0) :
    Fast (fun j : Σ i, Fin (d.family.arity (a i)) => d.family.budget (a j.1))
      (fun j => pair (d.family.arg (a j.1)) (unary j.2.val))
      (fun j => d.family.arg (d.family.child (a j.1) j.2)) := by
  obtain ⟨s,v,z,eq⟩ := d.inner a pos
  rw [eq]
  exact h.child z

theorem child_fast (a : ι → Node X) :
    Fast (fun j : Σ i, Fin (d.family.arity (a i)) => d.family.budget (a j.1))
      (fun j => pair (d.family.arg (a j.1)) (unary j.2.val))
      (fun j => d.family.arg (d.family.child (a j.1) j.2)) := by
  let I := Σ i, Fin (d.family.arity (a i))
  let b := fun j : I => a j.1
  have p : ∀ j, (b j).1 ≠ 0 := by
    intro j
    have n : 0 < d.family.arity (b j) := Nat.zero_lt_of_lt j.2.isLt
    generalize b j = u at n ⊢
    rcases u with ⟨_|s,v,x⟩
    · exact False.elim ((lt_irrefl 0) n)
    · exact Nat.succ_ne_zero _
  exact (h.child_fast_inner b p).reindex fun j : I => ⟨j,j.2⟩

theorem finish_fast (a : ι → Node X) :
    Fast (d.family.budget ∘ a)
      (fun i => pair (d.family.arg (a i))
        (vec (d.family.arity (a i)) fun j => d.family.val (d.family.child (a i) j)))
      (d.family.val ∘ a) := by
  let tab := fun n => vec (d.family.arity n) fun j => d.family.val (d.family.child n j)
  let x := fun n => pair (d.family.arg n) (tab n)
  have read (b : ι → Node X) :
      Fast (d.family.budget ∘ b) (x ∘ b) (d.family.arg ∘ b) := by
    have carry := h.results
      (fun j : Σ i, Fin (d.family.arity (b i)) => d.family.child (b j.1) j.2)
    have e : (fun j : Σ i, Fin (d.family.arity (b i)) => d.family.budget (b j.1)) =
        d.family.budget ∘ (fun j => d.family.child (b j.1) j.2) :=
      funext fun j => (d.family.same _ _).symm
    rw [← e] at carry
    have vecsize := Small.vec (fun i j => d.family.val (d.family.child (b i) j))
      (h.count_fast b).small carry
    exact (Fast.refl ((h.arguments b).pair vecsize)).fst
  apply h.split a x d.family.val (read a)
  · intro β v z b
    have base : Small (d.family.budget ∘ b) (fun i => (tab (b i)).length) :=
      Small.const _ 0
    exact (Fast.refl ((h.arguments b).pair base)).fst.trans (h.leaf z)
  · intro β s v z _
    exact h.finish z

theorem uniform : Uniform d.family where
  work a := h.work fun i => (a i).2.2
  result := h.results
  arity := h.count_fast
  child := h.child_fast
  finish := h.finish_fast

theorem fast {s v : ι → ℕ} (a : ∀ i, X (s i) (v i)) :
    Fast (fun i => d.budget (a i)) (fun i => d.arg (a i)) (fun i => d.val (a i)) :=
  h.uniform.fast (fun i => ⟨s i,v i,a i⟩)
end Local
end Sudoku.Frontier.Offset.Tree.Descent

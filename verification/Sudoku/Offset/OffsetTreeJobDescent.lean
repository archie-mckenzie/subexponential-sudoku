import Sudoku.Offset.OffsetTreeJobBase
/-! A homogeneous recursion rule for a family of typed calls. A nonleaf
decreases both indices by one. The program needs only the first index
to tell whether it has reached a leaf. -/
namespace Sudoku.Frontier.Offset.Tree
universe u

structure Descent (X : ℕ → ℕ → Type u) where
  budget : ∀ {s v}, X s v → ℕ
  work : ∀ {s v}, X s v → ℕ
  arg : ∀ {s v}, X s v → Bits
  val : ∀ {s v}, X s v → Bits
  arity : ∀ {s v}, X (s+1) (v+1) → ℕ
  next : ∀ {s v} (x : X (s+1) (v+1)), Fin (arity x) → X s v
  axes : ∀ {s v}, X s v → s ≤ v
  positive : ∀ {v} (x : X 0 v), 1 ≤ work x
  bound : ∀ {s v} (x : X (s+1) (v+1)), 1 + ∑ j, work (next x j) ≤ work x
  same : ∀ {s v} (x : X (s+1) (v+1)) j, budget (next x j) = budget x

namespace Descent
variable {X : ℕ → ℕ → Type u} (d : Descent X)

abbrev Node (X : ℕ → ℕ → Type u) := Σ s, Σ v, X s v

def count : Node X → ℕ
  | ⟨0,_,_⟩ => 0
  | ⟨_+1,0,_⟩ => 0
  | ⟨_+1,_+1,x⟩ => d.arity x

def step : (n : Node X) → Fin (d.count n) → Node X
  | ⟨0,_,_⟩, j => Fin.elim0 j
  | ⟨_+1,0,_⟩, j => Fin.elim0 j
  | ⟨s+1,v+1,x⟩, j => ⟨s,v,d.next x j⟩

def family : Family (Node X) where
  arity := d.count
  child := d.step
  work n := d.work n.2.2
  budget n := d.budget n.2.2
  arg n := d.arg n.2.2
  val n := d.val n.2.2
  bound := by
    rintro ⟨_|s,v,x⟩
    · have : IsEmpty (Fin (d.count ⟨0,v,x⟩)) := Fin.isEmpty
      rw [Finset.sum_of_isEmpty,Nat.add_zero]
      exact d.positive x
    · cases v with
      | zero => have := d.axes x; omega
      | succ v => exact d.bound x
  same := by
    rintro ⟨_|s,v,x⟩ j
    · exact Fin.elim0 j
    · cases v with
      | zero => exact Fin.elim0 j
      | succ v => exact d.same x j

/-- Uniform local execution is sufficient. The mathematical node type
can contain types and proofs, even though its input is a bit string. -/
structure Local : Prop where
  work : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i) (v i)),
    Small (fun i => d.budget (a i)) (fun i => d.work (a i))
  size : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i) (v i)),
    Small (fun i => d.budget (a i)) (fun i => (d.val (a i)).length)
  remaining : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i) (v i)),
    Fast (fun i => d.budget (a i)) (fun i => d.arg (a i)) (fun i => unary (s i))
  leaf : ∀ {ι : Type} {v : ι → ℕ} (a : ∀ i, X 0 (v i)),
    Fast (fun i => d.budget (a i)) (fun i => d.arg (a i)) (fun i => d.val (a i))
  arity : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i+1) (v i+1)),
    Fast (fun i => d.budget (a i)) (fun i => d.arg (a i)) (fun i => unary (d.arity (a i)))
  child : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i+1) (v i+1)),
    Fast (fun j : Σ i, Fin (d.arity (a i)) => d.budget (a j.1))
      (fun j => pair (d.arg (a j.1)) (unary j.2.val))
      (fun j => d.arg (d.next (a j.1) j.2))
  finish : ∀ {ι : Type} {s v : ι → ℕ} (a : ∀ i, X (s i+1) (v i+1)),
    Fast (fun i => d.budget (a i))
      (fun i => pair (d.arg (a i)) (vec (d.arity (a i)) fun j => d.val (d.next (a i) j)))
      (fun i => d.val (a i))

include d in
/-- A family with strictly positive first coordinates can be expressed
in predecessor form, including its second coordinates. -/
theorem inner {ι : Type} (a : ι → Node X) (h : ∀ i, (a i).1 ≠ 0) :
    ∃ (s v : ι → ℕ) (z : ∀ i, X (s i+1) (v i+1)), a = fun i => ⟨s i+1,v i+1,z i⟩ := by
  have e (i : ι) : ∃ (s v : ℕ) (z : X (s+1) (v+1)), a i = ⟨s+1,v+1,z⟩ := by
    have hh := h i
    have la := d.axes (a i).2.2
    generalize a i = n at hh la ⊢
    rcases n with ⟨_|s,_|v,z⟩
    · contradiction
    · contradiction
    · exact False.elim (Nat.not_succ_le_zero s la)
    · exact ⟨_,_,z,rfl⟩
  choose s v z eq using e
  exact ⟨s,v,z,funext eq⟩

theorem outer {ι : Type} (a : ι → Node X) (h : ∀ i, (a i).1 = 0) :
    ∃ (v : ι → ℕ) (z : ∀ i, X 0 (v i)), a = fun i => ⟨0,v i,z i⟩ := by
  have e (i : ι) : ∃ (v : ℕ) (z : X 0 v), a i = ⟨0,v,z⟩ := by
    have hh := h i
    generalize a i = n at hh ⊢
    rcases n with ⟨_|s,v,z⟩
    · exact ⟨_,z,rfl⟩
    · exact False.elim (Nat.succ_ne_zero s hh)
  choose v z eq using e
  exact ⟨v,z,funext eq⟩

end Descent
end Sudoku.Frontier.Offset.Tree

import Sudoku.Digits.Compiler.Language

/-! A finite register allocation for each fixed expression. A parent node
uses four registers, and each child reuses the same remaining workspace. -/
namespace Sudoku.Frontier.DigitWireLang

def Expr.slots {n : ℕ} (e : Expr n) : ℕ :=
  match e with
  | .arg _ | .lit _ => 4
  | .size a | .drop a => 4 + a.slots
  | .cat a b | .atBit a b => 4 + max a.slots b.slots
  | .tab a b | .letE a b => 4 + max a.slots b.slots
  | .ifHead c a b => 4 + max c.slots (max a.slots b.slots)

/-- Read ports may alias each other. The destination and each work port
are disjoint from the read ports, and work ports are mutually distinct. -/
structure Layout (n w S : ℕ) where
  inputs : Fin n → Fin S
  dst : Fin S
  work : Fin w → Fin S
  work_injective : Function.Injective work
  work_ne_dst : ∀ i, work i ≠ dst
  work_ne_input : ∀ i j, work i ≠ inputs j
  input_ne_dst : ∀ i, inputs i ≠ dst

namespace Layout
variable {n w S v : ℕ}

def standard (n w : ℕ) : Layout n w (n+1+w) where
  inputs i := ⟨i.val, by omega⟩
  dst := ⟨n, by omega⟩
  work j := ⟨n+1+j.val, by omega⟩
  work_injective := by
    intro i j h
    exact Fin.ext (by have := congrArg Fin.val h; change n+1+i.val = n+1+j.val at this; omega)
  work_ne_dst := by
    intro i h
    have := congrArg Fin.val h
    change n+1+i.val = n at this
    omega
  work_ne_input := by
    intro i j h
    have := congrArg Fin.val h
    change n+1+i.val = j.val at this
    omega
  input_ne_dst := by
    intro i h
    have := congrArg Fin.val h
    change i.val = n at this
    omega

variable (l : Layout n (4+w) S)

def fresh (i : Fin 4) : Fin S := l.work ⟨i.val, by omega⟩
def rest (j : Fin v) (h : v ≤ w) : Fin S := l.work ⟨4+j.val, by omega⟩

theorem fresh_injective : Function.Injective l.fresh := by
  intro i j h
  have h' := l.work_injective h
  exact Fin.ext (congrArg (fun k : Fin (4+w) => k.val) h')

@[simp] theorem fresh_inj {i j : Fin 4} : l.fresh i = l.fresh j ↔ i = j :=
  l.fresh_injective.eq_iff

@[simp] theorem fresh_ne_dst (i : Fin 4) : l.fresh i ≠ l.dst :=
  l.work_ne_dst _

@[simp] theorem fresh_ne_input (i : Fin 4) (j : Fin n) : l.fresh i ≠ l.inputs j :=
  l.work_ne_input _ _

@[simp] theorem rest_ne_fresh (j : Fin v) (h : v ≤ w) (i : Fin 4) :
    l.rest j h ≠ l.fresh i := by
  intro eq
  have heq := congrArg Fin.val (l.work_injective eq)
  change 4 + j.val = i.val at heq
  omega

@[simp] theorem rest_ne_dst (j : Fin v) (h : v ≤ w) : l.rest j h ≠ l.dst :=
  l.work_ne_dst _

@[simp] theorem rest_ne_input (j : Fin v) (h : v ≤ w) (i : Fin n) :
    l.rest j h ≠ l.inputs i := l.work_ne_input _ _

theorem rest_injective (h : v ≤ w) : Function.Injective (fun j : Fin v => l.rest j h) := by
  intro i j eq
  have heq := congrArg Fin.val (l.work_injective eq)
  change 4 + i.val = 4 + j.val at heq
  exact Fin.ext (by omega)

/-- Child workspace after reserving the four parent registers. -/
def keep (h : v ≤ w) : Layout n v S where
  inputs := l.inputs
  dst := l.dst
  work j := l.rest j h
  work_injective := l.rest_injective h
  work_ne_dst j := l.rest_ne_dst j h
  work_ne_input j := l.rest_ne_input j h
  input_ne_dst := l.input_ne_dst

/-- Compute a subexpression into a parent register. -/
def sub (i : Fin 4) (h : v ≤ w) : Layout n v S where
  inputs := l.inputs
  dst := l.fresh i
  work j := l.rest j h
  work_injective := l.rest_injective h
  work_ne_dst j := l.rest_ne_fresh j h i
  work_ne_input j := l.rest_ne_input j h
  input_ne_dst j := (l.fresh_ne_input i j).symm

/-- Extend the environment by a computed value or an iteration index. -/
def bind (i : Fin 4) (h : v ≤ w) : Layout (n+1) v S where
  inputs := Fin.cons (l.fresh i) l.inputs
  dst := l.dst
  work j := l.rest j h
  work_injective := l.rest_injective h
  work_ne_dst j := l.rest_ne_dst j h
  work_ne_input j := Fin.cases (by simp) (fun k => by simp)
  input_ne_dst := Fin.cases (by simp)
    (fun k => by simpa using l.input_ne_dst k)

end Layout
end Sudoku.Frontier.DigitWireLang

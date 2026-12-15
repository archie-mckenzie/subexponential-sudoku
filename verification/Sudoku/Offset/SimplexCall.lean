import Sudoku.Offset.SimplexTaperPacket
import Sudoku.Offset.SimplexBlockSplit

/-! The original positions are shared between the two determinants.
A row can depend on the whole choice at its site. Added rows are fixed.
The global default for inactive sites gives canonical restricted assignments. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexTaperPacket
open scoped Classical
noncomputable section

structure Pool where
  X : Type
  [sites : Fintype X]
  OptionAt : X → Type
  [options : ∀ x, Fintype (OptionAt x)]
  base : ∀ x, OptionAt x

attribute [instance] Pool.sites Pool.options

abbrev Pick (W : Pool) := ∀ x, W.OptionAt x
variable {W : Pool} {K I A B P F : Type} {u h S J : ℕ}

def live (W : Pool) (s : Finset W.X) : Finset (Pick W) :=
  univ.filter (fun a => ∀ x ∉ s, a x = W.base x)

def part (s : Finset W.X) (c : W.X → Bool) (b : Bool) :=
  s.filter (fun x => c x = b)

def Agrees (s : Finset W.X) (a b : Pick W) := ∀ x ∈ s, a x = b x

def Supports (s : Finset W.X) (f : Pick W → K) :=
  ∀ a b, Agrees s a b → f a = f b

variable [CommRing K]

def weight (s : Finset W.X) (t : ∀ x, W.OptionAt x → K) (a : Pick W) :=
  ∏ x ∈ s, t x (a x)

def join [Fintype I] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (s : Finset W.X) (t : ∀ x, W.OptionAt x → K)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K)
    (N : Pick W → Matrix (I ⊕ B) (I ⊕ B) K) :=
  ∑ a ∈ live W s, weight s t a * (M a).det * (N a).det

/-- A row reads at most one site. -/
structure Reads (site : I → W.X) {Y : Type}
    (f : Pick W → Matrix (I ⊕ A) Y K) : Prop where
  row : ∀ a b : Pick W, ∀ i, a (site i) = b (site i) → f a (.inl i) = f b (.inl i)
  extra : ∀ a b : Pick W, ∀ i, f a (.inr i) = f b (.inr i)

/-- The selected request and target slots. The position of an original
column can be permuted once to align its color with its original row. -/
structure Route (W : Pool) (I P F : Type) (u h S J : ℕ) where
  active : Finset W.X
  site : I → W.X
  mem : ∀ i, site i ∈ active
  word : W.X → Word u
  bij : Function.Bijective (fun x : ↥active => word x)
  col : I ≃ F × Slot u h S J
  addr : Pick W → I → P × Slot u h S J
  owner : ∀ a i, (addr a i).2.1 = word (site i)
  target : ∀ i, (col i).2.1 = word (site i)
  read : ∀ a b : Pick W, ∀ i, a (site i) = b (site i) → addr a i = addr b i

/-- The current polynomial factors before adding another variable. -/
structure Data (K P F : Type) (u h : ℕ) where
  U : Matrix P F K
  g : Fin u → Fin h
  a : Fin u → K
  v : P → Fin u → K
  w : P → Fin h → K

def Data.mat (d : Data K P F u h) (S J R : ℕ) :=
  merge d.U (fun t => kernel S J d.g d.a (fun i => d.a i - (d.a i)^R) (d.v t) (d.w t))

structure Fits (r : Route W I P F u h S J) (d : Data K P F u h) (R : ℕ)
    (M : Pick W → Matrix (I ⊕ A) (I ⊕ A) K) : Prop extends Reads r.site M where
  main : ∀ a i j, M a (.inl i) (.inl j) = d.mat S J R (r.addr a i) (r.col j)

end
end Sudoku.Frontier.SimplexCall

import Sudoku.Offset.SimplexTaperPacketBit
import Sudoku.Offset.SimplexTaperShellLaws
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A full word packet and a rectangular merger over the tag coordinates. -/
namespace Sudoku.Frontier.SimplexTaperPacket
open scoped Kronecker
open SimplexTaperShellPoly
noncomputable section

variable {u h S J : ℕ} {K P F : Type} [CommRing K]
local notation "B" => Slot u h S J
local notation "M" => Matrix B B K

def prodBits {A : Type} [Monoid A] (f : Fin u → A) := (List.ofFn f).prod

def baseBit (h S J : ℕ) (i : Fin u) (t : K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  1 + t • (bit K i ⊗ₖ (1 : Matrix (Key h S J) (Key h S J) K))

def gaugeBit (S J : ℕ) (i : Fin u) (k : Fin h) (t : K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  1 + t • (bit K i ⊗ₖ mult K S J k)

def shiftBits (u S J : ℕ) (w : Fin h → K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  (1 : Matrix (Word u) (Word u) K) ⊗ₖ SimplexTaperShellPoly.trans S J w

def base (h S J : ℕ) (a v : Fin u → K) :=
  prodBits (fun i => baseBit h S J i (a i * v i))

def gauge (S J : ℕ) (g : Fin u → Fin h) (p : Fin u → K) :=
  prodBits (fun i => gaugeBit S J i (g i) (p i))

def kernel (S J : ℕ) (g : Fin u → Fin h) (a p v : Fin u → K) (w : Fin h → K) :
    Matrix (Slot u h S J) (Slot u h S J) K :=
  base h S J a v * gauge S J g p * shiftBits u S J w * gauge S J g (-p)

def merge (U : Matrix P F K) (A : P → M) : Matrix (P × B) (F × B) K :=
  Matrix.of fun x y => U x.1 y.1 * A x.1 x.2 y.2

def omitBit {A : Type} [Monoid A] (i : Fin (u+1)) (f : Fin (u+1) → A) :=
  prodBits (f ∘ i.succAbove)

def baseRest (h S J : ℕ) (i : Fin (u+1)) (a v : Fin (u+1) → K) :=
  omitBit i (fun j => baseBit h S J j (a j * v j))

def gaugeRest (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h) (p : Fin (u+1) → K) :=
  omitBit i (fun j => gaugeBit S J j (g j) (p j))

def kernelRest (S J : ℕ) (i : Fin (u+1)) (g : Fin (u+1) → Fin h)
    (a p v : Fin (u+1) → K) (w : Fin h → K) :=
  baseRest h S J i a v * gaugeRest S J i g p * shiftBits (u+1) S J w *
    gaugeRest S J i g (-p)

end
end Sudoku.Frontier.SimplexTaperPacket

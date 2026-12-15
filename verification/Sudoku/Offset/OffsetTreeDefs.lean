import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTest

/-! A uniform recursion scheme whose node arity, subproblems and final
combiner may vary with the data. The logical node index and work measure
are not inputs to the program. -/
namespace Sudoku.Frontier.Offset

structure Tree (ι : Type) where
  arity : ι → ℕ
  child : ∀ i, Fin (arity i) → ι
  work : ι → ℕ
  bound : ∀ i, 1 + ∑ j, work (child i j) ≤ work i
  budget : ι → ℕ
  same : ∀ i j, budget (child i j) = budget i
  arg : ι → Bits
  val : ι → Bits

namespace Tree
variable {ι : Type} (t : Tree ι)

def prefixVals (i : ι) (k : ℕ) : Bits :=
  ((List.finRange (t.arity i)).take k).flatMap fun j => pair (t.val (t.child i j)) []

def frame (i : ι) (k : ℕ) : Bits := pair (t.arg i) (pair (unary k) (t.prefixVals i k))

def resume (q : Bits) (stack : List Bits) : Bits :=
  match stack with
  | [] => false :: q
  | a :: l => true :: false :: pair q (pair a (l.flatMap fun f => pair f []))

def stackBits (stack : List Bits) : Bits :=
  stack.flatMap fun f => pair f []

def enter (i : ι) (k : ℕ) (stack : List Bits) : Bits :=
  true :: true :: pair (t.frame i k) (stackBits stack)

end Tree
end Sudoku.Frontier.Offset

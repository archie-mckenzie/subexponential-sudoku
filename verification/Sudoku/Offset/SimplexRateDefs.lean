import Sudoku.Offset.SplitInheritance
import Sudoku.Offset.SimplexSizeDefs

/-! Sizes for the determinant contraction. The recursion depth s counts *remaining*
levels. Thus the call with s+1 levels left splits a block of size m k N s. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize
noncomputable section

def m (k N s : ℕ) := N / 2^(depth k - (s+1))

def order (C k N s : ℕ) := H C k (m k N s)

def count (n k : ℕ) := ∑ i ∈ range (k+1), n.choose i

def choices (k E L h : ℕ) :=
  2^(4*k+10) * (count E h * count L (h/k))^2

def branch (C k N : ℕ) (E L : ℕ → ℕ) (s : ℕ) :=
  choices k (E s) (L s) (order C k N s)

def slots (C k N s : ℕ) := 8 * order C k N s

/-- Bound on the whole contraction in binary logarithms, including
b₀ bits to run a leaf or the local algebraic operations at any call. -/
def bits (C k N b₀ : ℕ) :=
  b₀ + (4*C + 320) * (k.log2+1) * H C k N

def allowance (C k N b₀ : ℕ) (E L : ℕ → ℕ) (s n : ℕ) :=
  2^b₀ * SplitInheritance.overhead (branch C k N E L) s *
    (s+1)^(n + SplitInheritance.births (slots C k N) s)

end
end Sudoku.Frontier.SimplexRate

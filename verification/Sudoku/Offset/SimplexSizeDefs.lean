import Sudoku.Offset.SimplexTaperShell

/-! Integer parameters for the shell construction and its interpolation schedule. -/
namespace Sudoku.Frontier.SimplexSize
noncomputable section

def kOf (b : ℕ) : ℕ := (b.log2 / 16).log2 / 2

def u (k : ℕ) : ℕ := 2^(2*k)

def depth (k : ℕ) : ℕ := 6*k

def R (k : ℕ) : ℕ := k

def q (C k : ℕ) : ℕ := (C+3)*k

def r (k : ℕ) : ℕ := 4*k

def h (k : ℕ) : ℕ := u k / r k + 1

def J (k : ℕ) : ℕ := 2^k / (4*k*k)

def S (C k : ℕ) : ℕ := h k * (J k / q C k)

def V (C k : ℕ) : ℕ := (SimplexTaperShell.shell (h k) (S C k) (J k)).card

def K (C k : ℕ) : ℕ := 2^(u k) * V C k

def B (C k b : ℕ) : ℕ := 8*b^4 / (K C k)^2 + 1

def M (C k b : ℕ) : ℕ := (K C k)^2 * B C k b

def H (C k m : ℕ) : ℕ := C*(Nat.sqrt k + 1)*(m / 2^k)

end
end Sudoku.Frontier.SimplexSize

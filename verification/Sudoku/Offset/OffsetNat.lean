import Sudoku.Offset.OffsetFrame
import Sudoku.Digits.Wire.AdvancedArithmetic

/-! Unary operations for fixed programs. The comparison and division
expressions are evaluated over the framed operands on Boolean stacks. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang DigitWireArithmetic DigitWireAdvancedArithmetic

def unary (n : ℕ) : Bits := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n :=
  List.length_replicate

namespace Fast
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {a b : ι → ℕ}

theorem small (h : Fast B x (fun i => unary (a i))) : Small B a :=
  h.length.mono fun _ => (unary_length _).symm.le

theorem add (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (a i + b i)) :=
  (h.cat g).congr fun i => by simp [unary]

theorem sub (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (a i - b i)) :=
  ((h.pair g).expr (DigitWireArithmetic.sub fstExpr sndExpr)).congr
    fun i => by simp [unary]

theorem mul (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (a i * b i)) :=
  ((h.pair g).expr (DigitWireArithmetic.mul fstExpr sndExpr)).congr
    fun i => by simp [unary]

theorem div (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (a i / b i)) :=
  ((h.pair g).expr (divE fstExpr sndExpr)).congr fun i => by simp [unary]

theorem mod (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => unary (a i % b i)) :=
  ((h.pair g).expr (modE fstExpr sndExpr)).congr fun i => by simp [unary]

theorem lt (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => [decide (a i < b i)]) :=
  ((h.pair g).expr (ltE fstExpr sndExpr)).congr fun i => by simp

theorem le (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => [decide (a i ≤ b i)]) :=
  ((h.pair g).expr (leE fstExpr sndExpr)).congr fun i => by simp

theorem natEq (h : Fast B x (fun i => unary (a i))) (g : Fast B x (fun i => unary (b i))) :
    Fast B x (fun i => [decide (a i = b i)]) :=
  ((h.pair g).expr (eqE fstExpr sndExpr)).congr fun i => by simp

theorem pow (h : Fast B x (fun i => unary (a i))) (k : ℕ) :
    Fast B x (fun i => unary ((a i)^k)) :=
  (h.expr (DigitWireArithmetic.pow (.arg 0) k)).congr fun i => by simp [Expr.eval, unary]

theorem nthRoot (h : Fast B x (fun i => unary (a i))) (k : ℕ) (hk : 0 < k) :
    Fast B x (fun i => unary (Nat.nthRoot k (a i))) :=
  (h.expr (rootE k (.arg 0))).congr fun i => by
    simp only [rootE_eval _ _ _ hk, Expr.eval, unary_length]
    rfl

end Fast
end Sudoku.Frontier.Offset

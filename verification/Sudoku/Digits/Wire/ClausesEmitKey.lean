import Sudoku.Digits.Wire.AdvancedArithmetic
import Sudoku.Digits.Wire.ClausesEmit
import Sudoku.Digits.Wire.ClausesOrder

/-! The record selected by an enumerated key. The recursion is on the
fixed clause width, so this instantiates a single finite word expression
for every width. -/
namespace Sudoku.Frontier.DigitWireClausesEmit

open DigitWireLang DigitWireAdvancedArithmetic
variable {n : ℕ}

/-- Extract the fixed number of base digits from high to low. -/
def coordinates : ℕ → Expr n → Expr n → List (Expr n)
  | 0, _, _ => []
  | w+1, base, key =>
    let stride := DigitWireArithmetic.pow base w
    divE key stride :: coordinates w base (modE key stride)

theorem coordinates_decode (w : ℕ) (base key : Expr n) (env : Fin n → Word) :
    fromCoordinates ((coordinates w base key).map fun x => (x.eval env).length) =
      DigitWireClausesOrder.decode (base.eval env).length w (key.eval env).length := by
  induction w generalizing key with
  | zero => rfl
  | succ w ih =>
    simp only [coordinates, List.map_cons, divE_eval, List.length_replicate,
      DigitWireArithmetic.eval_pow, DigitWireClausesOrder.decode]
    cases h : (key.eval env).length / (base.eval env).length ^ w with
    | zero => rfl
    | succ p =>
      rw [fromCoordinates, ih]
      simp only [modE_eval, DigitWireArithmetic.eval_pow, List.length_replicate]

def keyRecord (w : ℕ) (base key : Expr n) : Expr n :=
  record (coordinates w base key)

@[simp] theorem eval_keyRecord (w : ℕ) (base key : Expr n) (env : Fin n → Word) :
    (keyRecord w base key).eval env = true :: SerializationWire.clauseFragment
      (DigitWireClausesOrder.decode (base.eval env).length w (key.eval env).length) := by
  rw [keyRecord, eval_record, coordinates_decode]

end Sudoku.Frontier.DigitWireClausesEmit

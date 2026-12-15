import Sudoku.Offset.OffsetResidue
import Sudoku.Offset.OffsetModuli

/-! Construct each tested modulus from the factorial and scan index. -/
namespace Sudoku.Frontier.Offset
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {u j : ι → ℕ}

theorem Fast.modulus (hu : Fast B x (fun i => unary (u i).factorial))
    (hj : Fast B x (fun i => unary (j i))) :
    Fast B x (fun i => unary (OffsetModuli.modulus (u i) (j i))) := by
  have one := Fast.const hu.1 (unary 1)
  have two := Fast.const hu.1 (unary 2)
  exact one.add ((two.mul hu).mul (hj.add one))

def Scalar.progression (hu : Fast B x (fun i => unary (u i).factorial))
    (hj : Fast B x (fun i => unary (j i))) :
    Scalar B x (fun i => ZMod (OffsetModuli.modulus (u i) (j i))) :=
  Scalar.residue (hu.modulus hj) fun _ => Nat.add_pos_left (by decide) _

end Sudoku.Frontier.Offset

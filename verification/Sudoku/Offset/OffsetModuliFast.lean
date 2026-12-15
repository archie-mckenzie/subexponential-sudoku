import Sudoku.Offset.OffsetModuliJoin
import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetTab

/-! Two vector reads and a bounded disjunction suffice to reduce
small-modulus scalar calls to one decision bit. The numerator n is a
specification parameter. The program never stores its unary expansion. -/
namespace Sudoku.Frontier.OffsetModuli
open Offset
noncomputable section

def encode {u j p s : ℕ} (z : OffsetModuli.Scalar u j p s) : Bits :=
  vec (p+1) fun a => vec (s+1) fun b => unary (extract z a.val b.val).val

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {u j p s a c b n : ι → ℕ}

theorem fast_extract {z : ∀ i, OffsetModuli.Scalar (u i) (j i) (p i) (s i)}
    (hz : Fast B x (fun i => encode (z i)))
    (ha : Fast B x (fun i => unary (a i))) (hc : Fast B x (fun i => unary (c i)))
    (la : ∀ i, a i ≤ p i) (lc : ∀ i, c i ≤ s i) :
    Fast B x (fun i => unary (extract (z i) (a i) (c i)).val) := by
  have first := Fast.get (n := fun i => p i + 1)
    (j := fun i => ⟨a i,Nat.lt_succ_of_le (la i)⟩)
    (f := fun i A => vec (s i + 1) fun C => unary (extract (z i) A.val C.val).val)
    hz ha
  exact Fast.get (n := fun i => s i + 1)
    (j := fun i => ⟨c i,Nat.lt_succ_of_le (lc i)⟩)
    (f := fun i C => unary (extract (z i) (a i) C.val).val) first hc

theorem fast_nonzero (hb : Fast B x (fun i => unary (b i)))
    (hn : ∀ i, n i ≤ 2^((b i)^6))
    (h : Fast (fun v : Σ i, Fin ((b i)^6+1) => B v.1)
      (fun v => pair (x v.1) (unary v.2.val))
      (fun v => unary (n v.1 : ZMod (modulus (u v.1) v.2.val)).val)) :
    Fast B x (fun i => [decide (n i ≠ 0)]) := by
  let f := fun i (v : Fin ((b i)^6+1)) =>
    decide (0 < (n i : ZMod (modulus (u i) v.val)).val)
  have len := (hb.pow 6).add (Fast.const hb.1 (unary 1))
  have any := Fast.anyFin f len ((Fast.const h.1 (unary 0)).lt h)
  apply any.congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, f, ZMod.val_pos]
  exact (detect (u i) (b i) (n i) (hn i)).symm

end
end Sudoku.Frontier.OffsetModuli

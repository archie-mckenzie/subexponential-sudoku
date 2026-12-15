import Sudoku.Offset.OffsetModuliSums
import Sudoku.Offset.OffsetSize

/-! Uniform unary programs for both positions in the two-marker output.
No table of routing data is supplied to the programs. -/
namespace Sudoku.Frontier.OffsetModuli
open Offset SimplexSize SimplexRateRoot
variable {ι : Type} {T b : ι → ℕ} {x : ι → Bits}
    (hb : Fast T x (fun i => unary (b i))) (good : ∀ i, SimplexSearch.ready (b i))
    (ht : Small T (fun i => 2^((b i)^3)))
    {d : ∀ i, Layout 64 (kOf (b i)) (b i)} {E : ∀ i, Finset (Candidate (b i))}
    (prep : ∀ i, (d i).Prepared (E i))

include hb good ht prep

theorem fast_primary : Fast T x (fun i => unary (∑ t, (d i).primary t)) :=
  (((Size.M hb good ht).mul (Size.u hb good)).div (Fast.const hb.1 (unary 2))).congr
    fun i => congrArg unary (primary_sum (prep i)).symm

theorem fast_secondary : Fast T x (fun i => unary (2 * ∑ t, (d i).secondary t)) := by
  have k := Size.K hb good ht
  have t := Size.B hb good ht
  have two := Fast.const hb.1 (unary 2)
  have r := (k.mul (k.sub (Fast.const hb.1 (unary 1)))).div two
  exact (two.mul ((t.mul (two.mul r)).mul (r.add (k.mul k)))).congr
    fun i => congrArg unary (secondary_sum (prep i)).symm

end Sudoku.Frontier.OffsetModuli

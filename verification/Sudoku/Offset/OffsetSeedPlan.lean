import Sudoku.Offset.OffsetSeedRing
import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetCatalogAPI

/-! Initialize a paid traversal at the actual band catalogue. Each
option index is local to one site. Its bound is the one-site instance
of the leaf estimate, even before illegal assignments are removed. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize SimplexRateRoot SimplexRate SimplexCallRoot
open SimplexSearch (large)
open SimplexTaperPacket (Word)
noncomputable section

theorem sites (q : Test) : 2^u (k q) ≤ b q ^ 4 :=
  ((Nat.pow_le_pow_right (by decide : 0 < 2) (show u (k q) ≤ 16*u (k q) by omega)).trans
    (side_lower (log_bounds (ok q).1).1)).trans (Nat.le_self_pow (by decide) _)

variable (g : OffsetCatalog.Compiled)

theorem options (q : Test) (x : (pool (g.z q.1)).X) :
    Fintype.card ((pool (g.z q.1)).OptionAt x) ≤ 2^baseBits (k q) (b q) := by
  refine (pool_cap (g.z q.1) x).trans ?_
  have bounds := log_bounds (ok q).1
  have h := leaf_bits (large (ok q)) bounds.1 bounds.2
    (show 1 ≤ 2^(u (k q) - depth (k q)) from Nat.one_le_pow _ _ (by decide))
    (le_refl (b q/2^u (k q) + 1))
  rw [one_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

def plan (q : Test) : Runner.Plan where
  b := b q
  ready := ok q
  j := q.2.val
  small := Nat.le_of_lt_succ q.2.isLt
  W := pool (g.z q.1)
  P := packs q.1
  F := tags q.1
  ep := ep q.1
  ef := ef q.1
  ex := ex q.1
  eo := g.e q.1
  sched := sched (large (ok q)) (log_bounds (ok q).1).1 (log_bounds (ok q).1).2 (g.z q.1)
  sites := by
    change Fintype.card (Word (u (k q))) ≤ _
    simpa [Word] using sites q
  options := options g q

abbrev hs (q : Test) := [A q,D q]

theorem limits (q : Test) : A q ≤ b q ^ 16 ∧ D q ≤ b q ^ 16 :=
  let lo := (log_bounds (ok q).1).1
  let a := large (ok q)
  SimplexResidueMarkers.size_bounds a lo (M_upper lo a.volume)

theorem code (q : Test) (v : R q) : (plan g q).code (hs q) v = encode v := rfl

end
end Sudoku.Frontier.Offset.Seed

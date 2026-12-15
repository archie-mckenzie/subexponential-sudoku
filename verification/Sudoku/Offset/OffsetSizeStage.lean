import Sudoku.Offset.OffsetSize
import Sudoku.Offset.SimplexSearch

/-! Variable dimensions needed by a recursive call. The remaining depth
and the local size may be recovered from an arbitrary input representation.
Neither value needs to be hard-coded into a loop. -/
namespace Sudoku.Frontier.Offset.Size
open SimplexSearch

variable {ι : Type} {T b : ι → ℕ} {x : ι → Bits}
variable (hb : Fast T x (fun i => unary (b i))) (good : ∀ i, ready (b i))
  (ht : Small T (fun i => 2^((b i)^3)))

local notation "κ" => (fun i => SimplexSize.kOf (b i))
local notation "N" => (fun i => SimplexSize.M 64 (κ i) (b i))

include hb

theorem group {j : ∀ i, Fin (SimplexSize.u (κ i))}
    (hj : Fast T x (fun i => unary (j i).val)) :
    Fast T x (fun i => unary (SimplexSize.group (κ i) (j i)).val) :=
  hj.div (r hb)

include good

theorem width {n : ι → ℕ} (hn : Fast T x (fun i => unary (n i))) :
    Fast T x (fun i => unary (SimplexSize.width (κ i) 64 (n i))) := by
  have p := ((Fast.const hb.1 (unary 4)).mul hn).mul ((powK hb good).pow 64)
  exact p.congr fun i => by rw [SimplexSize.width, ← pow_mul,Nat.mul_comm _ 64]

theorem D {n : ι → ℕ} (hn : Fast T x (fun i => unary (n i))) :
    Fast T x (fun i => unary (SimplexSize.D 64 (κ i) (n i))) := by
  have a := (kOf hb).mul (r hb)
  have d := hn.mul (a.mul ((Fast.const hb.1 (unary 3)).mul (J hb good)))
  have v := (Fast.const hb.1 (unary 64)).mul ((kOf hb).sqrt.add (Fast.const hb.1 (unary 1)))
  exact d.add (((hn.mul (powK hb good)).mul v).div (Fast.const hb.1 (unary 5)))

theorem m {n s : ι → ℕ} (hn : Fast T x (fun i => unary (n i)))
    (hs : Fast T x (fun i => unary (s i))) :
    Fast T x (fun i => unary (SimplexRate.m (κ i) (n i) (s i))) := by
  have e := (depth hb).sub (hs.add (Fast.const hb.1 (unary 1)))
  have se : Small T (fun i => 2^(SimplexSize.depth (κ i) - (s i+1))) := by
    refine ((words hb good).small).mono fun i => Nat.pow_le_pow_right (by decide) ?_
    have := (large (good i)).depth_room
    dsimp only
    omega
  exact hn.div ((Fast.const hb.1 (unary 2)).powVar e se)

theorem order {n s : ι → ℕ} (hn : Fast T x (fun i => unary (n i)))
    (hs : Fast T x (fun i => unary (s i))) :
    Fast T x (fun i => unary (SimplexRate.order 64 (κ i) (n i) (s i))) :=
  H hb good (m hb good hn hs)

theorem baseBits : Fast T x (fun i => unary (SimplexRate.baseBits (κ i) (b i))) :=
  (Fast.const hb.1 (unary 2)).mul ((hb.pow 4).div (powK hb good))

include ht

theorem first : Fast T x (fun i => unary (SimplexResidueRootRun.first 64 (κ i) (b i))) :=
  (M hb good ht).mul (u hb good)

theorem second : Fast T x (fun i => unary (SimplexResidueRootRun.second 64 (κ i) (b i))) :=
  (Fast.const hb.1 (unary 2)).mul
    ((M hb good ht).mul ((Fast.const hb.1 (unary 9)).mul ((K hb good ht).pow 2)))

theorem queryBits : Fast T x (fun i => unary (SimplexSearch.queryBits (b i))) := by
  have p := (Fast.const hb.1 (unary (4*64+320))).mul
    ((kOf hb).log2.add (Fast.const hb.1 (unary 1)))
  exact (baseBits hb good).add (p.mul (H hb good (M hb good ht)))

theorem stage {s : ι → ℕ} (hs : Fast T x (fun i => unary (s i))) :
    Fast T x (fun i => unary (SimplexRate.order 64 (κ i) (N i) (s i))) :=
  order hb good (M hb good ht) hs

theorem early {s : ι → ℕ} (hs : Fast T x (fun i => unary (s i))) :
    Fast T x (fun i => unary (SimplexCall.early 64 (κ i) (N i) (s i))) :=
  (stage hb good ht hs).mul ((kOf hb).pow 64)

theorem late {s : ι → ℕ} (hs : Fast T x (fun i => unary (s i))) :
    Fast T x (fun i => unary (SimplexCall.late (κ i) (N i) (s i))) :=
  (Fast.const hb.1 (unary 4)).mul (m hb good (M hb good ht) hs)

end Sudoku.Frontier.Offset.Size

import Sudoku.Offset.OffsetVec

/-! Recover the surrounding input under a bounded table index. -/
namespace Sudoku.Frontier.Offset.Kernel

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}

theorem ctx (hn : Fast B x (fun i => unary (n i))) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => x j.1) := by
  let π := fun j : Σ i, Fin (n i) => j.1
  have a : Small (B ∘ π) (fun j => (unary j.2.val).length) :=
    (hn.small.reindex π).mono fun j => (unary_length _).trans_le j.2.isLt.le
  exact (Fast.refl ((hn.1.reindex π).pair a)).fst

theorem ctxIdx (hn : Fast B x (fun i => unary (n i))) :
    Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val)) (fun j => unary j.2.val) :=
  (Fast.refl (ctx hn).1).snd

end Sudoku.Frontier.Offset.Kernel

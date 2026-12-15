import Sudoku.Offset.OffsetKernelInput
import Sudoku.Offset.OffsetKernelSlot
import Sudoku.Offset.OffsetSizeBudget

/-! Kernel dimensions and slot enumeration before entering the recursion. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexSize

noncomputable def shape {ι : Type} {b : ι → ℕ} {x : ι → Bits}
    (hb : Fast (fun i => Size.T (b i)) x (fun i => unary (b i)))
    (ok : ∀ i, SimplexSearch.ready (b i)) :
    Kernel.Shape (fun i => Size.T (b i)) x (fun i => u (kOf (b i))) (fun i => h (kOf (b i)))
      (fun i => S 64 (kOf (b i))) (fun i => J (kOf (b i))) (fun i => kOf (b i)) := by
  have hu := Size.u hb ok
  have hh := Size.h hb ok
  have hS := Size.S hb ok
  have hJ := Size.J hb ok
  exact ⟨hu, hh, hS, hJ, Size.kOf hb, (Small.base _).mono fun i => Size.shell_le (ok i),
    Kernel.slots hu hh hS hJ (Size.words hb ok).small (Size.small_box b ok), fun _ => rfl⟩

end Sudoku.Frontier.Offset.Seed

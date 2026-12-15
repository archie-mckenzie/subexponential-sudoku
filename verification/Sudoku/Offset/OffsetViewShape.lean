import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetJobStepBase
import Sudoku.Offset.OffsetSizeStage
import Sudoku.Offset.OffsetKernelSlot

/-! Compute the kernel dimensions and shell enumeration inside each job,
including the varying number of remaining axes. -/

namespace Sudoku.Frontier.Offset.Runner.View
open SimplexSize
noncomputable section
set_option maxHeartbeats 180000
attribute [local irreducible] Size.T
variable {ι : Type} {s v : ι → ℕ} {a : Jobs s v} {x : ι → Bits} (h : View a x)

include h

theorem smallWords : Small (fee a) (fun i => 2^(v i)) := by
  apply (Size.words h.side (fun i => (a i).p.ready)).small.mono
  intro i
  apply Nat.pow_le_pow_right (by decide)
  change v i ≤ u (a i).p.k
  have d : 2 * depth (a i).p.k ≤ u (a i).p.k := (a i).p.sched.toLarge.depth_room
  have := (a i).axes
  have := (a i).height
  omega

omit h in
theorem smallBox (a : Jobs s v) : Small (fee a)
    (fun i => (S 64 (a i).p.k+1)^(SimplexSize.h (a i).p.k)) :=
  Size.small_box _ fun i => (a i).p.ready

def shape : Kernel.Shape (fee a) x v (fun i => SimplexSize.h (a i).p.k)
    (fun i => S 64 (a i).p.k) (fun i => J (a i).p.k) (fun i => (a i).p.k) := by
  have hh := Size.h h.side (fun i => (a i).p.ready)
  have hS := Size.S h.side (fun i => (a i).p.ready)
  have hJ := Size.J h.side (fun i => (a i).p.ready)
  exact ⟨h.axes,hh,hS,hJ,Size.kOf h.side,(Small.base _).mono fun i => Size.shell_le (a i).p.ready,
    Kernel.slots h.axes hh hS hJ h.smallWords (smallBox a),fun _ => rfl⟩

omit h in
theorem precision {b : ∀ i, Job (s i+1) (v i+1)}
    (view : View (s := fun i => s i+1) (v := fun i => v i+1) b x) :
    Fast (fee b) x (fun i => unary (b i).H) := by
  have remaining : Fast (fee b) x (fun i => unary (s i)) :=
    (view.remaining.sub (Fast.const view.side.1 (unary 1))).congr fun i => by simp
  exact Size.stage view.side (fun i => (b i).p.ready) (Size.small_cubic _) remaining

end
end Sudoku.Frontier.Offset.Runner.View

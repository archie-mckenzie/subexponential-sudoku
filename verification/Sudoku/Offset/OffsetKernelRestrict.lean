import Sudoku.Offset.OffsetKernelSlack
import Sudoku.Offset.OffsetKernelMatrixOps

/-! Restriction to the complement of the top layer, used in the lower
boundary rows. There is no call to an oracle for membership in this set. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall Finset
noncomputable section

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)] {r : Scalar B x K}
  {u h S J R : ι → ℕ}

def clipped {u h S J : ℕ} {K : Type} [CommRing K]
    (M : Matrix (Slot u h S J) (Slot u h S J) K) :=
  Matrix.of (fun a b => if b ∈ slotStrip u h S J 0 then 0 else M a b)

theorem clipped_mul {u h S J : ℕ} {K : Type} [CommRing K]
    (M N : Matrix (Slot u h S J) (Slot u h S J) K) (a b : Slot u h S J) :
    (clipped M * N) a b = ∑ j ∈ (slotStrip u h S J 0)ᶜ, M a j * N j b := by
  rw [Matrix.mul_apply, ← sum_add_sum_compl (slotStrip u h S J 0)]
  have hzero : ∑ j ∈ slotStrip u h S J 0, clipped M a j * N j b = 0 :=
    sum_eq_zero (fun j hj => by simp [clipped,hj])
  rw [hzero, zero_add]
  exact sum_congr rfl fun j hj => by simp [clipped,mem_compl.mp hj]

private theorem clip_if {u h S J : ℕ} {K : Type} [CommRing K]
    (rep : K → Bits) (M : Matrix (Slot u h S J) (Slot u h S J) K) (a b : Slot u h S J) :
    (if decide (SimplexTaperSize.weight b.2.val none = 0)
      then rep 0 else rep (M a b)) = rep (clipped M a b) := by
  simp only [clipped,Matrix.of_apply,slotStrip_mem,decide_eq_true_eq]
  split <;> rfl

private theorem restrictEntry {a b : ∀ i, Slots u h S J i}
    (M : ∀ i, Matrix (Slots u h S J i) (Slots u h S J i) (K i))
    (s : Shape B x u h S J R) (hb : Fast B x (fun i => slot (b i)))
    (m : r.Has (fun i => M i (a i) (b i))) :
    r.Has (fun i => clipped (M i) (a i) (b i)) := by
  have h := slack (a := b) s hb
  have f := (h.natEq (Fast.const h.1 (unary 0))).cond r.zero m
  exact f.congr fun i => clip_if (r.rep i) (M i) (a i) (b i)

set_option maxHeartbeats 600000 in
theorem Shape.clipped {M : ∀ i, Matrix (Slots u h S J i) (Slots u h S J i) (K i)}
    (s : Shape B x u h S J R) (m : Mat r s.dom M) :
    Mat r s.dom (fun i => Kernel.clipped (M i)) := by
  let π := fun j : Arguments (Slots u h S J) => j.1
  have c := s.dom.self.fst
  have a : Fast (B ∘ π) (operands x s.dom.rep) (fun j => slot j.2.2) :=
    s.dom.self.snd.snd.congr (fun j => congrFun (s.enc j.1) j.2.2)
  exact restrictEntry (r := r.pull π c) (a := fun j => j.2.1) (b := fun j => j.2.2)
    (fun j => M j.1) (s.pull π c) a m

end
end Sudoku.Frontier.Offset.Kernel

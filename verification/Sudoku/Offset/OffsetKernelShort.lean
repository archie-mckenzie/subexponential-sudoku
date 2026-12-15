import Sudoku.Offset.OffsetKernelTriple

/-! The reduced packet and the delayed rectangular term. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
set_option maxHeartbeats 1400000
set_option Elab.async false
section Identity
variable {n h S J R : ℕ} {K P F : Type} [CommRing K]
  (d : Data K P F (n+1) h) (j : Fin (n+1))
  (a : P × Slot (n+1) h S J) (b : F × Slot (n+1) h S J)
private theorem rest_eq (R : ℕ) :
    d.U a.1 b.1 * (d.front S J R j a.1 * shiftBits (n+1) S J (d.w a.1) *
      d.tail S J R j) a.2 b.2 = d.rest S J R j a b := by
  simp only [Data.rest,merge,Matrix.of_apply,kernelRest,Data.front,Data.tail,
    show d.taper R = fun i => d.a i - d.a i ^ R from rfl]
private theorem late_eq (R : ℕ) :
    d.U a.1 b.1 * (d.delayed R j a.1 * (d.front S J R j a.1 *
      lateCore S J j (d.w a.1) * d.tail S J R j) a.2 b.2) = d.late S J R j a b := by
  simp only [Data.late,merge,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
end Identity

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {h S J R : ι → ℕ} {r : Scalar B x K}
  {P F : ι → Type} {p : Port P} {f : Port F}
namespace Short
variable {n : ι → ℕ} {d : Datum K P F (fun i => n i+1) h}
    {s : Shape B x (fun i => n i+1) h S J R}
    {j : ∀ i, Fin (n i+1)} (g : Short s r j) (m : Inputs r p f d)
include g m
variable {a : ∀ i, P i × Slots (fun i => n i+1) h S J i} {b : ∀ i, F i × Slots (fun i => n i+1) h S J i}
theorem rest
    (ha : Fast B x (fun i => pair (p i (a i).1) (slot (a i).2)))
    (hb : Fast B x (fun i => pair (f i (b i).1) (slot (b i).2))) :
    r.Has (fun i => (d i).rest (S i) (J i) (R i) (j i) (a i) (b i)) := by
  have e := s.triple (r := r) (a := fun i => (a i).2) (b := fun i => (b i).2)
    (fun i => (d i).front (S i) (J i) (R i) (j i) (a i).1)
    (fun i => shiftBits (n i+1) (S i) (J i) ((d i).w (a i).1))
    (fun i => (d i).tail (S i) (J i) (R i) (j i))
    (g.front m (z := fun i => (a i).1) ha.fst)
    (s.shift (r := r) (w := fun i => (d i).w (a i).1) (m.readW ha.fst))
    (g.tail m) ha.snd hb.snd
  have d' := r.mul (m.readU ha.fst hb.fst) e
  exact d'.congr (fun i => congrArg (r.rep i) (rest_eq (d i) (j i) (a i) (b i) (R i)))

theorem late
    (hj : Idx B x j)
    (ha : Fast B x (fun i => pair (p i (a i).1) (slot (a i).2)))
    (hb : Fast B x (fun i => pair (f i (b i).1) (slot (b i).2))) :
    r.Has (fun i => (d i).late (S i) (J i) (R i) (j i) (a i) (b i)) := by
  have e := s.triple (r := r) (a := fun i => (a i).2) (b := fun i => (b i).2)
    (fun i => (d i).front (S i) (J i) (R i) (j i) (a i).1)
    (fun i => lateCore (S i) (J i) (j i) ((d i).w (a i).1))
    (fun i => (d i).tail (S i) (J i) (R i) (j i))
    (g.front m (z := fun i => (a i).1) ha.fst)
    (s.late (r := r) (w := fun i => (d i).w (a i).1) (j := j) (m.readW ha.fst) hj)
    (g.tail m) ha.snd hb.snd
  have d' := r.mul (m.readU ha.fst hb.fst) (r.mul (m.delayed s hj ha.fst) e)
  exact d'.congr (fun i => congrArg (r.rep i) (late_eq (d i) (j i) (a i) (b i) (R i)))

end Short
end
end Sudoku.Frontier.Offset.Kernel

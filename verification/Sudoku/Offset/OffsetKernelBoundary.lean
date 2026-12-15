import Sudoku.Offset.OffsetKernelShort
import Sudoku.Offset.OffsetKernelProducts
import Sudoku.Offset.OffsetKernelRestrict
import Sudoku.Offset.OffsetKernelSlotVec
import Sudoku.Offset.OffsetKernelCases

/-! Entry formulas for the two boundary seams. On the common (top)
boundary we sum over all slots on the left. On the separate (bottom)
boundary the sum on the right omits the top slots. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall Matrix
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {P F K : ι → Type} [∀ i, CommRing (K i)]
  {n h S J R : ι → ℕ} {r : Scalar B x K} {p : Port P} {f : Port F}
  {d : Datum K P F (fun i => n i+1) h}
  {s : Shape B x (fun i => n i+1) h S J R}
  {j : ∀ i, Fin (n i+1)}

private theorem delta {A : ι → Type} [∀ i, DecidableEq (A i)]
    {e : Port A} (inj : ∀ i, Function.Injective (e i)) {a b : ∀ i, A i}
    (ha : Fast B x (fun i => e i (a i))) (hb : Fast B x (fun i => e i (b i)))
    {t : ∀ i, K i} (ht : r.Has t) :
    r.Has (fun i => if a i = b i then t i else 0) := by
  apply ((ha.eq hb).cond ht r.zero).congr
  intro i
  simp only [decide_eq_true_eq, (inj i).eq_iff]
  split <;> rfl

namespace Short
variable (g : Short s r j) (m : Inputs r p f d)
    {a : ∀ i, P i × Slots (fun i => n i+1) h S J i} {b : ∀ i, F i × Slots (fun i => n i+1) h S J i}
    {t : ∀ i, TopDir (F i) (n i+1) (h i) (S i) (J i)}
    {w : ∀ i, BottomDir (P i) (n i+1) (h i) (S i) (J i)}
    (hj : Idx B x j)
    (ha : Fast B x (fun i => pair (p i (a i).1) (slot (a i).2)))
    (hb : Fast B x (fun i => pair (f i (b i).1) (slot (b i).2)))
    (ht : Fast B x (fun i => pair (f i (t i).1) (slot (t i).2.val)))
    (hw : Fast B x (fun i => pair (p i (w i).1) (slot (w i).2.val)))

include g m hj ha ht in
theorem topLeft [∀ i, DecidableEq (P i)] :
    r.Has (fun i => (d i).left (S i) (J i) (R i) (j i) (a i) (.inl (.inl (t i)))) := by
  have z := Mat.mul (g.front m ha.fst) (Short.edge (s := s) m hj ha.fst)
  have e := s.eval (r := r) (z := fun i => (a i).2) (w := fun i => (t i).2.val) z ha.snd ht.snd
  exact r.mul (m.coefficient s hj) (r.mul (m.readU ha.fst ht.fst) e)

include g m hj ha hw in
theorem botLeft [∀ i, DecidableEq (P i)] :
    r.Has (fun i => (d i).left (S i) (J i) (R i) (j i) (a i) (.inl (.inr (w i)))) := by
  have e := s.eval (r := r) (z := fun i => (a i).2) (w := fun i => (w i).2.val) (g.front m ha.fst) ha.snd hw.snd
  have q := delta (a := fun i => (w i).1) (b := fun i => (a i).1) m.pinj hw.fst ha.fst e
  exact r.mul (m.coefficient s hj) q

include g m hb ht in
theorem topRight [∀ i, DecidableEq (F i)] :
    r.Has (fun i => (d i).right (S i) (J i) (R i) (j i) (.inl (.inl (t i))) (b i)) := by
  have e := s.eval (r := r) (z := fun i => (t i).2.val) (w := fun i => (b i).2) (g.tail m) ht.snd hb.snd
  exact delta (a := fun i => (t i).1) (b := fun i => (b i).1) m.finj ht.fst hb.fst e

include g m hj hb hw in
theorem botRight [∀ i, DecidableEq (F i)] :
    r.Has (fun i => (d i).right (S i) (J i) (R i) (j i) (.inl (.inr (w i))) (b i)) := by
  have z := Mat.mul (s.clipped (Short.edge (s := s) m hj hw.fst)) (g.tail m)
  have e := s.eval (r := r) (z := fun i => (w i).2.val) (w := fun i => (b i).2) z hw.snd hb.snd
  apply (r.mul (m.readU hw.fst hb.fst) e).congr
  intro i
  exact congrArg (r.rep i) (congrArg (fun v => (d i).U (w i).1 (b i).1 * v)
    (clipped_mul ((d i).edge (S i) (J i) (j i) (w i).1)
      ((d i).tail (S i) (J i) (R i) (j i)) (w i).2.val (b i).2))

include m hb in
theorem lastRight [∀ i, DecidableEq (F i)] {v : ∀ i, F i × Slots (fun i => n i+1) h S J i}
    (hv : Fast B x (fun i => pair (f i (v i).1) (slot (v i).2))) :
    r.Has (fun i => (d i).right (S i) (J i) (R i) (j i) (.inr (v i)) (b i)) := by
  have inj : ∀ i, Function.Injective (fun q : F i × Slots (fun i => n i+1) h S J i => pair (f i q.1) (slot q.2)) :=
    fun i _ _ h => Prod.ext (m.finj i (pair_inj h).1) (slot_inj (pair_inj h).2)
  have e := delta (r := r) (a := v) (b := b) (t := fun _ => 1) inj hv hb r.one
  apply e.congr
  intro i
  simp only [Data.right,fromRows_apply_inr,Matrix.one_apply]

end Short
end
end Sudoku.Frontier.Offset.Kernel

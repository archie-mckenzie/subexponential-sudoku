import Sudoku.Offset.OffsetKernelFactorBasic
import Sudoku.Offset.OffsetKernelSlotVec

/-! Fixed programs for the elementary matrices. Coordinates of the two
slots, the split index, the affected variable and the scalar parameters
are all computed from the same input. -/
namespace Sudoku.Frontier.Offset.Kernel.Factor
open SimplexTaperPacket SimplexTaperShellPoly
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {K : ι → Type} [∀ i, CommRing (K i)] (r : Scalar B x K)
    {u h S J : ι → ℕ} {i : ∀ j, Fin (u j)} {k : ∀ j, Fin (h j)}
    {t : ∀ j, K j} {w : ∀ j, Fin (h j) → K j}

theorem overwrite {a : ∀ j, Word (u j)}
    (hu : Fast B x (fun j => unary (u j)))
    (ha : Fast B x (fun j => word (a j)))
    (hi : Fast B x (fun j => unary (i j).val)) (flag : Bool) :
    Fast B x (fun j => word (Function.update (a j) (i j) flag)) := by
  let π : (Σ j, Fin (u j)) → ι := Sigma.fst
  have c := input hu
  have val := (c.fst.trans (ha.reindex π)).get
    (n := fun p : Σ j, Fin (u j) => u p.1) (j := fun p => p.2) c.snd
  have idx := c.fst.trans (hi.reindex π)
  apply Fast.vec (fun j m => [Function.update (a j) (i j) flag m]) hu
  apply ((c.snd.natEq idx).cond (Fast.const c.1 [flag]) val).congr
  intro p
  simp only [π,decide_eq_true_eq,Fin.val_inj]
  split
  · simp_all only [Function.update_self]
  · rw [Function.update_of_ne (by assumption)]

theorem bitEntry {a b : ∀ j, Word (u j)}
    (hu : Fast B x (fun j => unary (u j)))
    (ha : Fast B x (fun j => word (a j)))
    (hb : Fast B x (fun j => word (b j)))
    (hi : Fast B x (fun j => unary (i j).val)) :
    r.Has (fun j => bit (K j) (i j) (a j) (b j)) := by
  have part (f : Bool) := diag r
    (a := fun j => Function.update (a j) (i j) f) (b := b)
    (f := fun j => @word (u j)) (fun _ => word_inj) (overwrite hu ha hi f) hb
  apply (r.sub (part false) (part true)).congr
  intro j
  simp only [bit,Matrix.of_apply,Matrix.one_apply]

variable {a b : ∀ j, Slot (u j) (h j) (S j) (J j)}
    (hu : Fast B x (fun j => unary (u j)))
    (hh : Fast B x (fun j => unary (h j)))
    (sm : Small B (fun j => 2^(S j)))
    (ha : Fast B x (fun j => slot (a j)))
    (hb : Fast B x (fun j => slot (b j)))
    (hi : Fast B x (fun j => unary (i j).val))
    (hk : Fast B x (fun j => unary (k j).val))
    (ht : r.Has t)
    (hw : Fast B x (fun j => vec (h j) (fun l => r.rep j (w j l))))

include ha hb

private theorem wordOne :
    r.Has (fun j => (1 : Matrix (Word (u j)) (Word (u j)) (K j)) (a j).1 (b j).1) :=
  diag r (a := fun j => (a j).1) (b := fun j => (b j).1)
    (f := fun j => @word (u j)) (fun _ => word_inj) ha.fst hb.fst

private theorem slotOne :
    r.Has (fun j => (1 : Matrix (Slot (u j) (h j) (S j) (J j))
      (Slot (u j) (h j) (S j) (J j)) (K j)) (a j) (b j)) :=
  diag r (a := a) (b := b) (f := fun j => @slot (u j) (h j) (S j) (J j))
    (fun _ => slot_inj) ha hb

include hu hi in
theorem bitLift :
    r.Has (fun j => SimplexTaperPacket.bitLift (K j) (h j) (S j) (J j)
      (i j) (a j) (b j)) :=
  r.mul (bitEntry r hu ha.fst hb.fst hi)
    (diag r (a := fun j => (a j).2) (b := fun j => (b j).2)
      (f := fun j => @key (h j) (S j) (J j)) (fun _ => key_inj) ha.snd hb.snd)

include hh hk in
theorem variableLift :
    r.Has (fun j => SimplexTaperPacket.variableLift (K j) (u j) (S j) (J j)
      (k j) (a j) (b j)) :=
  r.mul (wordOne r ha hb) (multEntry r (a := fun j => (a j).2)
    (b := fun j => (b j).2) hh ha.snd hb.snd hk)

include hu hi ht in
theorem baseBit :
    r.Has (fun j => SimplexTaperPacket.baseBit (h j) (S j) (J j)
      (i j) (t j) (a j) (b j)) :=
  r.add (slotOne r ha hb) (r.mul ht (bitLift r hu ha hb hi))

include hu hh hi hk ht in
theorem gaugeBit :
    r.Has (fun j => SimplexTaperPacket.gaugeBit (S j) (J j)
      (i j) (k j) (t j) (a j) (b j)) :=
  r.add (slotOne r ha hb) (r.mul ht (r.mul (bitEntry r hu ha.fst hb.fst hi)
    (multEntry r (a := fun j => (a j).2) (b := fun j => (b j).2) hh ha.snd hb.snd hk)))

include hh sm hw in
theorem shiftBits :
    r.Has (fun j => SimplexTaperPacket.shiftBits (u j) (S j) (J j)
      (w j) (a j) (b j)) :=
  r.mul (wordOne r ha hb) (transEntry r (a := fun j => (a j).2)
    (b := fun j => (b j).2) hh sm ha.snd hb.snd hw)

include hu hh sm hi hw in
theorem lateCore :
    r.Has (fun j => SimplexTaperPacket.lateCore (S j) (J j)
      (i j) (w j) (a j) (b j)) :=
  r.mul (bitEntry r hu ha.fst hb.fst hi) (transEntry r (a := fun j => (a j).2)
    (b := fun j => (b j).2) hh sm ha.snd hb.snd hw)

end Sudoku.Frontier.Offset.Kernel.Factor

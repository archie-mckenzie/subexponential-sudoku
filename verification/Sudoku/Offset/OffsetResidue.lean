import Sudoku.Offset.OffsetScalar
import Sudoku.Offset.OffsetNatBits

/-! Arithmetic over positive composite moduli. Operand words, including
intermediate residues, have at most the modulus many bits. -/
namespace Sudoku.Frontier.Offset.Scalar
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {m : ι → ℕ}

private theorem sub_val {n : ℕ} (hn : 0 < n) (a b : ZMod n) :
    (a - b).val = (a.val + n - b.val) % n := by
  let : NeZero n := ⟨hn.ne'⟩
  have h : b.val ≤ a.val + n := (ZMod.val_lt b).le.trans (Nat.le_add_left ..)
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub h, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
    ZMod.natCast_zmod_val, add_zero]

private def encode (m : ι → ℕ) (i : ι) (a : ZMod (m i)) := unary a.val

private theorem bounded (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i) :
    Small (fun j : Σ i, ZMod (m i) => B j.1) (fun j => (encode m j.1 j.2).length) := by
  apply (hm.small.reindex Sigma.fst).mono
  intro j
  let : NeZero (m j.1) := ⟨(hp j.1).ne'⟩
  rw [encode, unary_length]
  exact (ZMod.val_lt _).le

private theorem inputs (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i) :
    Fast (fun j : Arguments (fun i => ZMod (m i)) => B j.1)
      (operands x (encode m)) (operands x (encode m)) := by
  let J := Arguments (fun i => ZMod (m i))
  let π : J → ι := Sigma.fst
  have sz := bounded hm hp
  have a := sz.reindex fun j : J => ⟨j.1,j.2.1⟩
  have b := sz.reindex fun j : J => ⟨j.1,j.2.2⟩
  have c := hm.1.reindex π
  apply Fast.refl
  simp only [operands, pair_length]
  exact ((c.add (.const _ 1)).add c).add (((a.add (.const _ 1)).add a).add b)

/-- A single family of programs performs the full ring interface, even
when the modulus changes with the input. -/
def residue (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i) :
    Scalar B x (fun i => ZMod (m i)) where
  rep := encode m
  size := bounded hm hp
  zero := by
    apply (Fast.const hm.1 (unary 0)).congr
    intro i
    simp [encode]
  one := by
    apply ((Fast.const hm.1 (unary 1)).mod hm).congr
    intro i
    rw [encode, ZMod.val_one_eq_one_mod]
  plus := by
    have h := inputs hm hp
    have r := h.fst.trans (hm.reindex Sigma.fst)
    apply ((h.snd.fst.add h.snd.snd).mod r).congr
    intro j
    let : NeZero (m j.1) := ⟨(hp j.1).ne'⟩
    rw [encode, ZMod.val_add]
  minus := by
    have h := inputs hm hp
    have r := h.fst.trans (hm.reindex Sigma.fst)
    apply (((h.snd.fst.add r).sub h.snd.snd).mod r).congr
    intro j
    rw [encode, sub_val (hp j.1)]
  times := by
    have h := inputs hm hp
    have r := h.fst.trans (hm.reindex Sigma.fst)
    apply ((h.snd.fst.mul h.snd.snd).mod r).congr
    intro j
    rw [encode, ZMod.val_mul]

@[simp] theorem residue_rep (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i)
    (i : ι) (z : ZMod (m i)) :
    (residue hm hp).rep i z = unary z.val := rfl

end Sudoku.Frontier.Offset.Scalar

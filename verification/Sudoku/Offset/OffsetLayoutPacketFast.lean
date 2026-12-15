import Sudoku.Offset.OffsetLayoutPacket
import Sudoku.Offset.OffsetKernelSlotWord

/-! The address of a request consists of a binary displacement, a
translated column number and its ordinal among earlier targets that
share its bin and owner. The two table scans below use the same order
as the routing construction. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset SimplexOffsetPacking SimplexOffset SimplexOffsetBits
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}

def packetBits {u k h : ℕ} (p : Packet (Word u) k h) : Bits :=
  pair (Kernel.word p.1) (pair (unary p.2.1.val) (unary p.2.2.val))

private theorem fastXor {u : ι → ℕ} {a b : ∀ i, Word (u i)}
    (hu : Fast B x (fun i => unary (u i)))
    (ha : Fast B x (fun i => Kernel.word (a i)))
    (hb : Fast B x (fun i => Kernel.word (b i))) :
    Fast B x (fun i => Kernel.word (SimplexOffsetBits.xor (a i) (b i))) := by
  let π := fun j : Σ i, Fin (u i) => j.1
  have t := Kernel.arg hu
  have A := (t.fst.trans (ha.reindex π)).get (j := fun j => j.2) t.snd
  have C := (t.fst.trans (hb.reindex π)).get (j := fun j => j.2) t.snd
  apply Fast.vec _ hu
  apply (A.cond C.not C).congr
  intro j
  simp only [π, SimplexOffsetBits.xor]
  cases a j.1 j.2 <;> cases b j.1 j.2 <;> rfl

private theorem fastCount {n w : ι → ℕ} (a b c : ∀ i, Fin (n i) → ℕ)
    (p : ∀ i, Fin (n i) → Fin (w i) → Bool)
    (r : ∀ i, Fin (n i)) (v : ∀ i, Fin (w i))
    (hn : Fast B x (fun i => unary (n i)))
    (hs : Fast B x (fun i => vec (n i) (fun j =>
      pair (unary (a i j)) (pair (unary (b i j)) (unary (c i j))))))
    (ho : Fast B x (fun i => vec (n i) (fun j => vec (w i) (fun k => [p i j k]))))
    (hr : Fast B x (fun i => unary (r i).val))
    (hv : Fast B x (fun i => unary (v i).val)) :
    Fast B x (fun i => unary (univ.filter fun j : Fin (n i) =>
      j.val < (r i).val ∧ p i j (v i) = true ∧ a i j = a i (r i) ∧ b i j = b i (r i)).card) := by
  let I := Σ i, Fin (n i)
  let π : I → ι := fun j => j.1
  let test (i : ι) (j : Fin (n i)) := decide (j.val < (r i).val) &&
    (p i j (v i) && (decide (a i j = a i (r i)) && decide (b i j = b i (r i))))
  have t := Kernel.arg hn
  have old := t.snd.lt (t.fst.trans (hr.reindex π))
  have atj := (t.fst.trans (hs.reindex π)).get (j := fun j => j.2) t.snd
  have atr := t.fst.trans ((hs.get (j := r) hr).reindex π)
  have owner := (t.fst.trans (ho.reindex π)).get (j := fun j => j.2) t.snd
  have ix := t.fst.trans (hv.reindex π)
  have load := Fast.get (n := fun j : I => w j.1)
    (f := fun j k => [p j.1 j.2 k]) (j := fun j : I => v j.1) owner ix
  have g := old.and (load.and ((atj.fst.natEq atr.fst).and
    (atj.snd.fst.natEq atr.snd.fst)))
  exact (Fast.countFin test hn g).congr fun i => by simp [test]

private theorem same_bin {A : Type} {u K D : ℕ} (code : (Word u × A) ↪ Fin K)
    (p q : Slot A u K D) : p.1 = q.1 ↔
      (code p.1.1).val = (code q.1.1).val ∧ p.1.2.val = q.1.2.val := by
  rw [← Fin.ext_iff, ← Fin.ext_iff, code.injective.eq_iff, Prod.ext_iff]

variable {T A : ι → Type} [∀ i, DecidableEq (A i)] {n u K D H : ι → ℕ}

theorem fastPacket (idx : ∀ i, T i ≃ Fin (n i))
    (d : ∀ i, Routing (T i) (A i) (u i) (K i) (D i) (H i))
    (r : ∀ i, Request (d i).owners)
    (ht : ∀ i, ((d i).packet (r i)).2.2.val =
      (univ.filter fun j : Fin (n i) => j.val < (idx i (r i).1).val ∧
        (r i).2.val ∈ (d i).owners ((idx i).symm j) ∧
          ((d i).f ((idx i).symm j)).1 = ((d i).f (r i).1).1).card)
    (hK : Fast B x (fun i => unary (K i)))
    (hn : Fast B x (fun i => unary (n i)))
    (hu : Fast B x (fun i => unary (u i)))
    (hw : Fast B x (fun i => unary (2^u i)))
    (hs : Fast B x (fun i => vec (n i) (fun j =>
      let f := (d i).f ((idx i).symm j)
      pair (unary ((d i).code f.1.1).val) (pair (unary f.1.2.val) (unary f.2.val)))))
    (hv : Fast B x (fun i => vec (n i) (fun j =>
      Kernel.word ((d i).f ((idx i).symm j)).1.1.1)))
    (ho : Fast B x (fun i => vec (n i) (fun j => vec (2^u i) (fun k =>
      [decide (Kernel.wordEquiv (u i) k ∈ (d i).owners ((idx i).symm j))]))))
    (hr : Fast B x (fun i => unary (idx i (r i).1).val))
    (ha : Fast B x (fun i => Kernel.word (r i).2.val)) :
    Fast B x (fun i => packetBits ((d i).packet (r i))) := by
  let f := fun i j => (d i).f ((idx i).symm j)
  let a := fun i j => ((d i).code (f i j).1.1).val
  let b := fun i j => (f i j).1.2.val
  let c := fun i j => (f i j).2.val
  let p := fun i j k => decide (Kernel.wordEquiv (u i) k ∈ (d i).owners ((idx i).symm j))
  let s := fun i => idx i (r i).1
  let v := fun i => (Kernel.wordEquiv (u i)).symm (r i).2.val
  have rank := Kernel.rankWord hu hw.small (w := fun i => (r i).2.val) ha
  have g : Fast B x (fun i => unary ((d i).packet (r i)).2.2.val) := by
    apply (fastCount a b c p s v hn hs ho hr rank).congr
    intro i
    rw [ht i]
    apply congrArg unary
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    simp only [p, v, a, b, s, f, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      decide_eq_true_eq, same_bin (d i).code]
  have tgt := hs.get (j := s) hr
  have off := (tgt.snd.fst.add hK).sub tgt.fst
  have xor := fastXor (a := fun i => (r i).2.val) (b := fun i => (f i (s i)).1.1.1)
    hu ha (hv.get (j := s) hr)
  apply (xor.pair (off.pair g)).congr
  intro i
  simp only [packetBits, (d i).hx, (d i).ho, s, f, Equiv.symm_apply_apply]

end Sudoku.Frontier.Offset.Layout

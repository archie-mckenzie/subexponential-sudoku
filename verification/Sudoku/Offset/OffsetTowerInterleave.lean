import Sudoku.Offset.OffsetTowerTree
import Sudoku.Offset.OffsetTowerDigits

/-! One level of the conversion in either direction. A table indexed by
q and then k is stored linearly at q + m*k. Every accessed address is
computed by the same code for all table sizes. -/
namespace Sudoku.Frontier.Offset.Tower

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {m h : ι → ℕ} {f : ι → ℕ → Bits}

def linear (m : ℕ) (a : ℕ → Bits) := vec m (fun i => a i.val)
def rows (m h : ℕ) (a : ℕ → Bits) :=
  vec m (fun q => vec h (fun k => a (q.val+m*k.val)))

private theorem reshape (hm : Fast B x (fun i => unary (m i)))
    (hh : Fast B x (fun i => unary (h i))) (hp : ∀ i, 0 < m i) :
    Fast B x (fun i => rows (m i) (h i) (f i)) ↔
      Fast B x (fun i => linear (m i*h i) (f i)) := by
  constructor
  · intro u
    apply Fast.vec (fun i j => f i j.val) (hm.mul hh)
    let I := Σ i, Fin (m i * h i)
    let π : I → ι := Sigma.fst
    let q : ∀ j : I, Fin (m j.1) := fun j => ⟨j.2.val % m j.1,Nat.mod_lt _ (hp _)⟩
    let k : ∀ j : I, Fin (h j.1) := fun j => ⟨j.2.val / m j.1,
      (Nat.div_lt_iff_lt_mul (hp _)).mpr (j.2.isLt.trans_eq (Nat.mul_comm _ _))⟩
    have inp := Scalar.extendFin (hm.mul hh)
    have radix := inp.fst.trans (hm.reindex π)
    have r := Fast.get (n := m ∘ π) (j := q)
      (f := fun j i => vec (h j.1) (fun t => f j.1 (i.val + m j.1*t.val)))
      (inp.fst.trans (u.reindex π)) (inp.snd.mod radix)
    have e := Fast.get (n := h ∘ π) (j := k)
      (f := fun j t => f j.1 ((q j).val + m j.1*t.val)) r (inp.snd.div radix)
    exact e.congr fun j => congrArg (f j.1) (Nat.mod_add_div _ _)
  · intro u
    apply Fast.vec (fun i q => vec (h i) (fun k => f i (q.val+m i*k.val))) hm
    let I := Σ i, Fin (m i)
    let π : I → ι := Sigma.fst
    have inp := Scalar.extendFin hm
    have n := inp.fst.trans (hh.reindex π)
    apply Fast.vec (fun (t : I) k => f t.1 (t.2.val + m t.1*k.val)) n
    let J := Σ t : I, Fin (h t.1)
    let p : J → ι := fun j => j.1.1
    let addr : ∀ j : J, Fin (m (p j)*h (p j)) := fun j => ⟨j.1.2.val + m (p j)*j.2.val, by
      have hj : j.1.2.val < m (p j) := j.1.2.isLt
      have hk : j.2.val+1 ≤ h (p j) := j.2.isLt
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (m (p j)) hk)
      rw [Nat.mul_succ,Nat.add_comm]
      exact Nat.add_lt_add_left hj _⟩
    have inp' := Scalar.extendFin n
    have r := inp'.fst.fst.trans (hm.reindex p)
    exact Fast.get (n:=fun j : J => m (p j)*h (p j)) (j := addr)
      (f := fun j i => f (p j) i.val)
      (inp'.fst.fst.trans (u.reindex p)) (inp'.fst.snd.add (r.mul inp'.snd))

variable {hs : ι → List ℕ}

theorem layer_step (n : ∀ i, Fin (hs i).length)
    (len : Fast B x (fun i => unary (hs i).length))
    (tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a))))
    (pos : ∀ i a, a ∈ hs i → 0 < a)
    (sz : Small B (fun i => overhead (hs i)))
    (hn : Fast B x (fun i => unary (n i).val)) :
    Fast B x (fun i => layer (hs i) (f i) (n i).val) ↔
      Fast B x (fun i => layer (hs i) (f i) ((n i).val+1)) := by
  have radix := Fast.get (n:=fun i => (hs i).length) (j:=n)
    (f:=fun i a => unary ((hs i).get a)) tab hn
  have m := prod_take_fast len tab pos (sz.mono fun _ => prod_le _) hn (fun i => (n i).isLt.le)
  have before : (fun i => layer (hs i) (f i) (n i).val) =
      (fun i => rows (width (hs i) (n i).val) ((hs i).get (n i))
        (cell (hs i) (f i) ((n i).val+1))) := by
    funext i
    simp only [layer,child (hs i) (f i) (n i),rows]
  have after : (fun i => layer (hs i) (f i) ((n i).val+1)) =
      (fun i => linear (width (hs i) (n i).val * (hs i).get (n i))
        (cell (hs i) (f i) ((n i).val+1))) := by
    funext i
    exact congrArg (fun a => linear a (cell (hs i) (f i) ((n i).val+1))) (width_step _ _)
  rw [before,after]
  exact reshape m radix (fun i => width_pos _ (pos i) _)

end Sudoku.Frontier.Offset.Tower

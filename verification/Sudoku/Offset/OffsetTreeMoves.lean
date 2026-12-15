import Sudoku.Offset.OffsetTreeMovesBase

/-! A completed child is appended to its parent's partial vector. A
single leading bit dispatches the two sorts of states. -/
namespace Sudoku.Frontier.Offset.Tree
open private limit input output visit_fast from Sudoku.Offset.OffsetTreeMovesBase
variable {ι : Type} (t : Tree ι)

private structure Back where
  node : ι
  idx : Fin (t.arity node)
  stack : List Bits

private def cap (a : Back t) := t.budget a.node + (stackBits a.stack).length
private def start (a : Back t) :=
  (resume (t.val (t.child a.node a.idx)) (t.frame a.node a.idx.val :: a.stack)).tail
private def next (a : Back t) := t.enter a.node (a.idx.val+1) a.stack

variable {t}

private theorem back_fast (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i))) :
    Fast (cap t) (start t) (next t) := by
  obtain ⟨d,h⟩ := t.frame_le hv ha
  have f : Small (cap t) (fun a => (t.frame a.node a.idx.val).length) :=
    ⟨d,fun a => (h _ _ a.idx.isLt.le).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) _) d)⟩
  have v : Small (cap t) (fun a => (t.val (t.child a.node a.idx)).length) := by
    obtain ⟨e,g⟩ := hv
    refine ⟨e,fun a => (g (t.child a.node a.idx)).trans ?_⟩
    rw [t.same]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) _) e
  have s : Small (cap t) (fun a => (stackBits a.stack).length) :=
    (Small.base _).mono (fun _ => Nat.le_add_left ..)
  have init : Fast (cap t) (start t) (start t) :=
    Fast.refl ((v.pair (f.pair s)).add (.const _ 1))
  have cur : Fast (cap t) (start t) (fun a => pair (t.val (t.child a.node a.idx))
      (pair (t.frame a.node a.idx.val) (stackBits a.stack))) := init.tail
  have fr := cur.snd.fst
  have index := fr.snd.fst.add (Fast.const init.1 (unary 1))
  have acc := fr.snd.snd.cat (cur.fst.pair (Fast.const init.1 []))
  apply ((Fast.const init.1 [true,true]).cat
    ((fr.fst.pair (index.pair acc)).pair cur.snd.snd)).congr
  intro a
  simp only [next, enter, frame, prefix_next]
  rfl

private theorem dispatch {α : Type} {B : α → ℕ} {x y : α → Bits}
    {p q : Code} {g : Bool} {n : α → ℕ}
    (hx : Small B (fun i => (x i).length)) (hb : Small B n)
    (r : ∀ i, Run (if g then p else q) (x i) (y i) (n i))
    (h : ∀ i, (x i).headD false = g) :
    ∃ d : ℕ, ∀ i, ∃ m, Run (.test (.atom (.arg 0)) p q) (x i) (y i) m ∧
      m ≤ (B i + 2)^d := by
  let cost i := DigitWireLang.wrap (x i).length
  have c : Small B cost := (Small.const B 1000).mul ((hx.add (.const _ 2)).pow 4)
  obtain ⟨d,hd⟩ := ((c.add hb).add ((Small.const _ 2).mul hx)).add (.const _ 10)
  refine ⟨d,fun i => ⟨_,?_,hd i⟩⟩
  have step : Run (.atom (.arg 0)) (x i) (x i) (cost i) := .atom (.arg 0) _
  apply step.test
  rw [h]
  exact r i

variable (t)
theorem moves
    (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i)))
    (hc : Fast (fun j : Σ i, Fin (t.arity i) => t.budget j.1)
      (fun j => pair (t.arg j.1) (unary j.2.val)) (fun j => t.arg (t.child j.1 j.2)))
    (hf : Fast t.budget (fun i => pair (t.arg i) (vec (t.arity i) fun j => t.val (t.child i j))) t.val) :
    ∃ p d, t.Moves p d := by
  obtain ⟨hs,p,u,hu,hp⟩ := visit_fast hv ha hc hf
  obtain ⟨ht,q,v,hv,hq⟩ := back_fast hv ha
  obtain ⟨c,hc⟩ := dispatch (p := p) (q := q) (g := true) (y := output t)
    hs hu hp (fun _ => rfl)
  obtain ⟨d,hd⟩ := dispatch (p := p) (q := q) (g := false) (y := next t)
    ht hv hq (fun _ => rfl)
  refine ⟨.test (.atom (.arg 0)) p q,max c d,?_,?_,?_⟩
  · intro i j s
    obtain ⟨n,r,b⟩ := hc ⟨i,j.val,j.isLt.le,s⟩
    change Run _ _ (if h : j.val < t.arity i then
      t.enter (t.child i ⟨j.val,h⟩) 0 (t.frame i j.val :: s) else resume (t.val i) s) n at r
    rw [dite_eq_left j.isLt] at r
    exact ⟨n,r,b.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))⟩
  · intro i s
    obtain ⟨n,r,b⟩ := hc ⟨i,t.arity i,le_rfl,s⟩
    simp only [output,lt_self_iff_false,dite_false] at r
    exact ⟨n,r,b.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))⟩
  · intro i j s
    obtain ⟨n,r,b⟩ := hd ⟨i,j,s⟩
    exact ⟨n,r,b.trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))⟩
end Sudoku.Frontier.Offset.Tree

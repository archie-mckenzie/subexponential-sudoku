import Sudoku.Offset.OffsetTreeSize

/-! One source expression for every position in a traversal. The program
does not receive the logical node index or a stack depth. -/
namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} (t : Tree ι)

/-- Cursor in a node, before deciding whether to call another child
or combine the completed children. -/
structure Visit where
  node : ι
  k : ℕ
  ready : k ≤ t.arity node
  stack : List Bits

private def limit (a : Visit t) := t.budget a.node + (stackBits a.stack).length
private def input (a : Visit t) := (t.enter a.node a.k a.stack).tail
private def output (a : Visit t) :=
  if h : a.k < t.arity a.node then
    t.enter (t.child a.node ⟨a.k,h⟩) 0 (t.frame a.node a.k :: a.stack)
  else resume (t.val a.node) a.stack

variable {t}

private theorem widen {α : Type} {B C : α → ℕ} {x y : α → Bits}
    (h : Fast B x y) (hb : ∀ i, B i ≤ C i) : Fast C x y := by
  obtain ⟨⟨d,hd⟩,p,n,⟨e,he⟩,r⟩ := h
  exact ⟨⟨d,fun i => (hd i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hb i) _) d)⟩,
    p,n,⟨e,fun i => (he i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hb i) _) e)⟩,r⟩

private theorem visit_small (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i))) :
    Small (limit t) (fun a => (input t a).length) := by
  obtain ⟨d,h⟩ := t.frame_le hv ha
  have f : Small (limit t) (fun a => (t.frame a.node a.k).length) :=
    ⟨d,fun a => (h _ _ a.ready).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) _) d)⟩
  have s : Small (limit t) (fun a => (stackBits a.stack).length) :=
    (Small.base _).mono (fun _ => Nat.le_add_left ..)
  exact ((f.pair s).add (.const _ 1))

private theorem resume_fast {α : Type} {B : α → ℕ} {x y : α → Bits} {s : α → List Bits}
    (h : Fast B x y) (hs : Fast B x (fun i => stackBits (s i))) :
    Fast B x (fun i => resume (y i) (s i)) := by
  have yes := (Fast.const h.1 [false]).cat h
  have no := (Fast.const h.1 [true,false]).cat (h.pair hs)
  apply ((hs.eq (Fast.const h.1 [])).cond yes no).congr
  intro i
  cases s i with
  | nil => simp [resume]
  | cons a l =>
    have ne : pair a (stackBits l) ≠ [] := by
      intro e
      have he := congrArg List.length e
      simp only [pair_length,List.length_nil] at he
      omega
    simp only [stack_cons,decide_eq_true_eq,ite_eq_right ne]
    rfl

private theorem visit_fast
    (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i)))
    (hc : Fast (fun j : Σ i, Fin (t.arity i) => t.budget j.1)
      (fun j => pair (t.arg j.1) (unary j.2.val)) (fun j => t.arg (t.child j.1 j.2)))
    (hf : Fast t.budget (fun i => pair (t.arg i) (vec (t.arity i) fun j => t.val (t.child i j))) t.val) :
    Fast (limit t) (input t) (output t) := by
  have cur : Fast (limit t) (input t) (fun a => pair (t.frame a.node a.k) (stackBits a.stack)) :=
    (Fast.refl (visit_small hv ha)).tail
  have ar : Fast (limit t) (input t) (fun a => unary (t.arity a.node)) :=
    cur.fst.fst.trans (widen (ha.reindex Visit.node) (fun _ => Nat.le_add_right ..))
  have g := cur.fst.snd.fst.lt ar
  apply g.test
  · let Asked := {a : Visit t // decide (a.k < t.arity a.node) = true}
    let j (a : Asked) : Σ i, Fin (t.arity i) := ⟨a.val.node,a.val.k,of_decide_eq_true a.property⟩
    have h := cur.reindex (fun a : Asked => a.val)
    have read : Fast (limit t ∘ (@Subtype.val _ (fun a : Visit t =>
          decide (a.k < t.arity a.node) = true))) (input t ∘ Subtype.val)
        (fun a => t.arg (t.child (j a).1 (j a).2)) :=
      (h.fst.fst.pair h.fst.snd.fst).trans
        (widen (hc.reindex j) (fun _ => Nat.le_add_right ..))
    have z := Fast.const h.1 []
    apply ((Fast.const h.1 [true,true]).cat
      ((read.pair (z.pair z)).pair h)).congr
    intro a
    have hh := of_decide_eq_true a.property
    simp only [Function.comp_apply,output,dite_eq_left hh,enter,frame,prefix_zero,stack_cons]
    rfl
  · let Done := {a : Visit t // decide (a.k < t.arity a.node) = false}
    have eq (a : Done) : a.val.k = t.arity a.val.node :=
      a.val.ready.antisymm (Nat.le_of_not_lt (of_decide_eq_false a.property))
    have h := cur.reindex (fun a : Done => a.val)
    have values := h.fst.snd.snd.congr
      (z := fun a => vec (t.arity a.val.node) fun j => t.val (t.child a.val.node j))
      (fun a => by simp only [eq a,prefix_full])
    have combine := (h.fst.fst.pair values).trans (widen
      (hf.reindex (fun a : Done => a.val.node)) (fun _ => Nat.le_add_right ..))
    apply (resume_fast combine h.snd).congr
    intro a
    simp only [Function.comp_apply,output,dite_eq_right (of_decide_eq_false a.property)]

end Sudoku.Frontier.Offset.Tree

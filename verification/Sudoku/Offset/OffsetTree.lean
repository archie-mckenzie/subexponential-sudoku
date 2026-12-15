import Sudoku.Offset.OffsetTreeDFS
import Sudoku.Offset.OffsetTreeMoves

/-! One fixed program performs the recursive evaluation even when the
arity, depth and widths of individual arguments vary. Neither bounds nor
node identifiers are supplied to the program. -/
namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} (t : Tree ι)

private theorem initial (hx : Small t.budget (fun i => (t.arg i).length)) :
    Fast t.budget t.arg (fun i => t.enter i 0 []) := by
  have z := Fast.const hx []
  exact ((Fast.const hx [true,true]).cat (((Fast.refl hx).pair (z.pair z)).pair z)).congr
    (fun i => by simp only [enter,frame,prefix_zero,stack_nil]; rfl)

private theorem run {p : Code} {d : ℕ} (c : t.Moves p d)
    (hw : Small t.budget t.work)
    (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i))) :
    Fast t.budget (fun i => t.enter i 0 []) t.val := by
  obtain ⟨j,frame_ok⟩ := t.frame_le hv ha
  obtain ⟨l,val_ok⟩ := hv
  let r : ∀ i, Limit t p (t.budget i) := fun i => {
    f := (t.budget i + 2)^j
    v := (t.budget i + 2)^l
    cap := t.work i * stackFee ((t.budget i + 2)^j)
    d := d
    frame_ok := fun a e k h => (frame_ok a k h).trans_eq (by rw [e])
    val_ok := fun a e => (val_ok a).trans_eq (by rw [e])
    code := c }
  have bound (i : ι) :
      ∃ n, Run (.loop p) (t.enter i 0 []) (t.val i) n ∧
        n ≤ 3*t.work i*(r i).allowance + 100*((r i).v + 2) := by
    have fits : (r i).Fits i [] := by
      unfold Limit.Fits
      rw [stack_nil,List.length_nil,Nat.zero_add]
    obtain ⟨n,h,u⟩ := (r i).traversal i [] rfl fits
    exact ⟨_,h.cont (.done p),Nat.add_le_add
      (u.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (val_ok i) _))⟩
  choose n hr hn using bound
  have f := Small.mkPow t.budget j
  have v := Small.mkPow t.budget l
  have fee : Small t.budget (fun i => stackFee (r i).f) := (f.add (.const _ 1)).add f
  have cap : Small t.budget (fun i => (r i).cap) := hw.mul fee
  have tick : Small t.budget (fun i => (r i).tick) :=
    (((Small.base t.budget).add cap).add (.const _ 2)).pow d
  have width : Small t.budget (fun i => (r i).width) :=
    ((((Small.const _ 2).add fee).add cap).add ((Small.const _ 2).mul v)).add (.const _ 1)
  have allowance : Small t.budget (fun i => (r i).allowance) :=
    tick.add ((Small.const _ 100).mul ((width.add tick).add (.const _ 2)))
  refine ⟨(t.initial ha.1).length, .loop p, n, ?_, hr⟩
  exact ((((Small.const _ 3).mul hw).mul allowance).add
    ((Small.const _ 100).mul (v.add (.const _ 2)))).mono hn

theorem fast (hw : Small t.budget t.work)
    (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i)))
    (hc : Fast (fun j : Σ i, Fin (t.arity i) => t.budget j.1)
      (fun j => pair (t.arg j.1) (unary j.2.val)) (fun j => t.arg (t.child j.1 j.2)))
    (hf : Fast t.budget (fun i => pair (t.arg i)
      (vec (t.arity i) fun j => t.val (t.child i j))) t.val) :
    Fast t.budget t.arg t.val := by
  obtain ⟨p,d,c⟩ := t.moves hv ha hc hf
  exact (t.initial ha.1).trans (t.run c hw hv ha)

end Sudoku.Frontier.Offset.Tree

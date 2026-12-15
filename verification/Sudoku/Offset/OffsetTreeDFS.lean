import Sudoku.Offset.OffsetTreeWalk

/-! Depth-first evaluation. Each node contributes one completion step.
Descending a tree edge and resuming its parent each cost one step, hence
at most three steps per node, with two steps saved at the root. -/
namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} {t : Tree ι}

theorem work_pos (t : Tree ι) (i : ι) : 1 ≤ t.work i :=
  (Nat.le_add_right ..).trans (t.bound i)

namespace Limit
open Finset
variable {p : Code} {b : ℕ} (r : Limit t p b)

def consumed (t : Tree ι) (i : ι) (k : ℕ) :=
  ∑ j ∈ univ.filter (fun j : Fin (t.arity i) => j.val < k), t.work (t.child i j)

theorem consumed_add (t : Tree ι) (i : ι) (j : Fin (t.arity i)) :
    consumed t i (j.val+1) = consumed t i j.val + t.work (t.child i j) := by
  have eq : univ.filter (fun u : Fin (t.arity i) => u.val < j.val+1) =
      insert j (univ.filter (fun u : Fin (t.arity i) => u.val < j.val)) := by
    ext u
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  rw [consumed,eq,sum_insert (by simp),Nat.add_comm]
  rfl

theorem consumed_full (t : Tree ι) (i : ι) :
    consumed t i (t.arity i) = ∑ j, t.work (t.child i j) := by
  have e : univ.filter (fun u : Fin (t.arity i) => u.val < t.arity i) = univ := by
    ext u
    exact mem_filter.trans (and_iff_left u.isLt)
  rw [consumed,e]

theorem traversal (i : ι) (s : List Bits) (e : t.budget i = b) (hs : r.Fits i s) :
    distance p (t.enter i 0 s) (resume (t.val i) s) ((3*t.work i-2)*r.allowance) := by
  induction i using (measure t.work).wf.induction generalizing s with
  | h i ih =>
    have part (k : ℕ) (hk : k ≤ t.arity i) :
        distance p (t.enter i 0 s) (t.enter i k s) (3*consumed t i k*r.allowance) := by
      induction k with
      | zero => exact ⟨0,.refl _,Nat.zero_le _⟩
      | succ k rec =>
        let j : Fin (t.arity i) := ⟨k,hk⟩
        have down := r.begin_call e hs j
        have up := r.end_call e hs j
        have go := ih (t.child i j) (decrease t i j) _
          ((t.same i j).trans e) (r.fits_child e hs j)
        have all := (rec (Nat.le_of_succ_le hk)).trans ((down.trans go).trans up)
        apply all.mono
        change _ ≤ 3 * consumed t i (j.val+1) * r.allowance
        have positive := t.work_pos (t.child i j)
        have mul : (3*t.work (t.child i j)-2)*r.allowance + 2*r.allowance =
            3*t.work (t.child i j)*r.allowance := by
          rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
        rw [consumed_add, Nat.mul_add 3, Nat.add_mul]
        change 3 * consumed t i j.val * r.allowance + _ ≤ _
        omega
    apply ((part _ le_rfl).trans (r.finish e hs)).mono
    rw [consumed_full, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by have := t.bound i; omega)

end Limit
end Sudoku.Frontier.Offset.Tree

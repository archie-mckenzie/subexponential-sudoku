import Sudoku.Offset.OffsetTreeTrace
namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} (t : Tree ι)

theorem prefix_size (i : ι) (k : ℕ) :
    (t.prefixVals i k).length ≤ (vec (t.arity i) (fun j => t.val (t.child i j))).length := by
  have h := congrArg (fun l : List (Fin (t.arity i)) =>
    l.flatMap fun j => pair (t.val (t.child i j)) []) (List.take_append_drop k (List.finRange (t.arity i)))
  rw [List.flatMap_append] at h
  unfold vec
  rw [← h,List.length_append]
  exact Nat.le_add_right _ _

theorem frame_le (hv : Small t.budget (fun i => (t.val i).length))
    (ha : Fast t.budget t.arg (fun i => unary (t.arity i))) :
    ∃ d : ℕ, ∀ i k, k ≤ t.arity i → (t.frame i k).length ≤ (t.budget i + 2)^d := by
  have v : Small (fun j : Σ i, Fin (t.arity i) => t.budget j.1)
      (fun j => (t.val (t.child j.1 j.2)).length) := by
    obtain ⟨e,h⟩ := hv
    exact ⟨e,fun j => (h (t.child j.1 j.2)).trans_eq (by simp [t.same])⟩
  have s := Small.vec (fun i j => t.val (t.child i j)) ha.small v
  obtain ⟨d,hd⟩ := ha.1.pair (ha.length.pair s)
  refine ⟨d,fun i k h => le_trans ?_ (hd i)⟩
  simp only [frame, pair_length,unary_length]
  gcongr
  exact t.prefix_size i k
end Sudoku.Frontier.Offset.Tree

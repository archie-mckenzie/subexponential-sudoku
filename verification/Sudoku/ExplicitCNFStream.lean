import Sudoku.ExplicitCNFSorted

/-!
# Sequential row emission and the explicit prefix indices

The single running counter in `emitRows` agrees with the prefix-sum offsets
of the indexed CNF. This connects the recursive stream specification to the
finite arithmetic indexing used in its satisfiability proof.
-/

namespace Sudoku.ExplicitCNFStream

open ExplicitCNFSorted ExplicitCNFIndices
open scoped BigOperators

variable {n m : ℕ}

def rowPrefix (rows : Fin n → List ℕ) (u : Fin n) : ℕ :=
  ∑ v : Fin u.val, ((rows (Fin.castLE u.isLt.le v)).length + 1)

@[simp] theorem prefix_zero (rows : Fin (n + 1) → List ℕ) : rowPrefix rows 0 = 0 := by
  simp [rowPrefix]

theorem prefix_succ (rows : Fin (n + 1) → List ℕ) (u : Fin n) :
    rowPrefix rows u.succ = (rows 0).length + 1 + rowPrefix (fun v => rows v.succ) u := by
  simp [rowPrefix, Fin.sum_univ_succ]

theorem emitRows_ofFn (base : ℕ) (rows : Fin n → List ℕ) :
    emitRows base (List.ofFn rows) =
      (List.ofFn (fun u => emitRow (base + rowPrefix rows u) (rows u))).flatten := by
  induction n generalizing base with
  | zero => simp [emitRows]
  | succ n ih =>
    simp only [List.ofFn_succ, emitRows, ih, List.flatten_cons, prefix_zero,
      Nat.add_zero, prefix_succ, Nat.add_assoc]

theorem emitRows_eq_sortedCodes (rows : Fin n → List (Fin m)) :
    emitRows m (List.ofFn (fun u => (rows u).map Fin.val)) = sortedCodes rows := by
  rw [emitRows_ofFn]
  unfold sortedCodes
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext u
  rw [rowSortedCodes_eq_emitRow]
  congr 1
  simp [rowPrefix, rowOffset]

end Sudoku.ExplicitCNFStream

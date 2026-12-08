import Sudoku.ExplicitCNFClauses

/-!
# Direct generation of sorted literal-code rows

Original variables precede every auxiliary variable. Consecutive counter
variables therefore give the literal order in each of the four transition
clauses directly. This construction performs no general literal-list sort.
Its specifications identify the result with canonical ordering within each
clause; ordering the family of clauses is a separate operation.
-/

namespace Sudoku.ExplicitCNFSorted

open OAI.Algorithms.SubexponentialSAT
open ExplicitCNFClauses ExplicitCNFIndices

def normalize (xs : List ℕ) : List ℕ := xs.toFinset.sort (· ≤ ·)

private theorem normalize_one (a : ℕ) : normalize [a] = [a] := by
  simp [normalize]

private theorem normalize_two (a b : ℕ) (h : a < b) : normalize [a, b] = [a, b] := by
  apply (List.toFinset_sort (· ≤ ·) (by simp; omega)).mpr
  simp
  omega

private theorem normalize_three (a b c : ℕ) (hab : a < b) (hbc : b < c) :
    normalize [a, b, c] = [a, b, c] := by
  apply (List.toFinset_sort (· ≤ ·) (by simp; omega)).mpr
  simp
  omega

/-- `x` is an original index and `p,p+1` are consecutive counter indices. -/
def transitionCodes (x p : ℕ) : List (List ℕ) :=
  [[2 * p, 2 * (p + 1) + 1],
   [2 * x, 2 * (p + 1) + 1],
   [2 * x + 1, 2 * p + 1, 2 * (p + 1)],
   [2 * x, 2 * p]]

/-- Stream the transition clauses while advancing the counter base. -/
def emitTransitions : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | base, x :: xs => transitionCodes x base ++ emitTransitions (base + 1) xs

/-- A single row in a form suitable for a native loop over unary indices. -/
def emitRow (base : ℕ) (xs : List ℕ) : List (List ℕ) :=
  [[2 * base], [2 * (base + xs.length) + 1]] ++ emitTransitions base xs

/-- Stream all rows, reserving `length + 1` consecutive counter variables. -/
def emitRows : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | base, xs :: rest => emitRow base xs ++ emitRows (base + xs.length + 1) rest

theorem emitTransitions_eq (base : ℕ) (xs : List ℕ) :
    emitTransitions base xs =
      (List.ofFn (fun i : Fin xs.length =>
        transitionCodes (xs.get i) (base + i.val))).flatten := by
  induction xs generalizing base with
  | nil => simp [emitTransitions]
  | cons x xs ih =>
    simp [emitTransitions, List.ofFn_succ, ih, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

theorem transitionCodes_eq_normalized (x p : ℕ) (hxp : x < p) :
    transitionCodes x p =
      ([[2 * p, 2 * (p + 1) + 1],
        [2 * x, 2 * (p + 1) + 1],
        [2 * p + 1, 2 * x + 1, 2 * (p + 1)],
        [2 * p, 2 * x]] : List (List ℕ)).map normalize := by
  have hc : ([2 * p + 1, 2 * x + 1, 2 * (p + 1)] : List ℕ).toFinset =
      [2 * x + 1, 2 * p + 1, 2 * (p + 1)].toFinset := by
    simp [Finset.insert_comm]
  have hd : ([2 * p, 2 * x] : List ℕ).toFinset = [2 * x, 2 * p].toFinset := by
    ext k
    simp [or_comm]
  have hcn : normalize [2 * p + 1, 2 * x + 1, 2 * (p + 1)] =
      [2 * x + 1, 2 * p + 1, 2 * (p + 1)] := by
    unfold normalize
    rw [hc]
    exact normalize_three _ _ _ (by omega) (by omega)
  have hdn : normalize [2 * p, 2 * x] = [2 * x, 2 * p] := by
    unfold normalize
    rw [hd]
    exact normalize_two _ _ (by omega)
  simp only [transitionCodes, List.map_cons, List.map_nil, hcn, hdn,
    normalize_two _ _ (by omega : 2 * p < 2 * (p + 1) + 1),
    normalize_two _ _ (by omega : 2 * x < 2 * (p + 1) + 1)]

variable {n m : ℕ}

/-- Direct arithmetic code generation for one incidence row. -/
def rowSortedCodes (rows : Fin n → List (Fin m)) (u : Fin n) : List (List ℕ) :=
  let base := m + rowOffset rows u
  [[2 * base], [2 * (base + (rows u).length) + 1]] ++
    (List.ofFn (fun i : Fin (rows u).length =>
      transitionCodes ((rows u).get i).val (base + i.val))).flatten

/-- The literal-sorted stream, still in requirement and transition order. -/
def sortedCodes (rows : Fin n → List (Fin m)) : List (List ℕ) :=
  (List.ofFn (rowSortedCodes rows)).flatten

theorem rowSortedCodes_eq_emitRow (rows : Fin n → List (Fin m)) (u : Fin n) :
    rowSortedCodes rows u =
      emitRow (m + rowOffset rows u) ((rows u).map Fin.val) := by
  simp [rowSortedCodes, emitRow, emitTransitions_eq]

theorem rowSortedCodes_eq (rows : Fin n → List (Fin m)) (u : Fin n) :
    rowSortedCodes rows u = (rowLiterals rows u).map (fun C =>
      normalize (C.map (fun l => Encoding.literalCode
        (SparseCoverCNF.renameLiteral (variableEquiv rows) l)))) := by
  let f := fun l : SAT.Literal (SparseCoverCNF.Var rows) =>
    Encoding.literalCode (SparseCoverCNF.renameLiteral (variableEquiv rows) l)
  have ht (i : Fin (rows u).length) :
      transitionCodes ((rows u).get i).val (m + rowOffset rows u + i.val) =
        (transitionLiterals (Sum.inl ((rows u).get i))
          (Sum.inr ⟨u, i.castSucc⟩) (Sum.inr ⟨u, i.succ⟩)).map
            (fun C => normalize (C.map f)) := by
    have hx := ((rows u).get i).isLt
    simpa [transitionLiterals, f, SparseCoverCNF.renameLiteral,
      Encoding.literalCode, Nat.add_assoc] using
      transitionCodes_eq_normalized ((rows u).get i).val
        (m + rowOffset rows u + i.val) (by omega)
  simp [rowSortedCodes, rowLiterals, formulaLiterals, List.map_flatten,
    List.map_ofFn, f, SparseCoverCNF.renameLiteral, Encoding.literalCode,
    normalize_one, Nat.add_assoc]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simpa [Function.comp_def, f, SparseCoverCNF.renameLiteral,
    Encoding.literalCode, Nat.add_assoc] using ht i

theorem sortedCodes_eq (rows : Fin n → List (Fin m)) :
    sortedCodes rows = (codes rows).map (fun C => C.toFinset.sort (· ≤ ·)) := by
  simp only [sortedCodes, codes, literals, originalLiterals, List.map_map,
    List.map_flatten, List.map_ofFn, Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext u
  simpa only [normalize] using rowSortedCodes_eq rows u

theorem length_sortedCodes (rows : Fin n → List (Fin m)) :
    (sortedCodes rows).length = 4 * incidenceCount rows + 2 * n := by
  rw [sortedCodes_eq, List.length_map, length_codes]

theorem sortedCodes_pairwise (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ sortedCodes rows) : C.Pairwise (· ≤ ·) := by
  rw [sortedCodes_eq] at hC
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  exact Finset.pairwise_sort _ _

theorem sortedCodes_nodup (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ sortedCodes rows) : C.Nodup := by
  rw [sortedCodes_eq] at hC
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  exact Finset.sort_nodup _ _

theorem sortedCodes_width (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ sortedCodes rows) : C.length ≤ 3 := by
  rw [sortedCodes_eq] at hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  rw [Finset.length_sort, List.toFinset_card_of_nodup (codes_nodup rows D hD)]
  exact codes_width rows D hD

theorem mem_sortedCodes_lt (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ sortedCodes rows) (k : ℕ) (hk : k ∈ C) :
    k < 2 * variableCount rows := by
  rw [sortedCodes_eq] at hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact mem_codes_lt rows D hD k (by simpa using hk)

end Sudoku.ExplicitCNFSorted

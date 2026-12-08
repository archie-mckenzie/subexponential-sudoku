import Sudoku.ExplicitCNFIndices
import OAI.Algorithms.SubexponentialSAT.Encoding

/-!
# Explicit ordered clause lists for the sparse-cover encoding

The lists in this module are generated in row and transition order. Their
finite-set meaning is the prefix-indexed CNF, and their lengths count every
generated clause. These executable finite-data operations and size bounds do
not assert a primitive-machine preprocessing running-time bound.
-/

namespace Sudoku.ExplicitCNFClauses

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem toFinset_map_eq (f : V → W) (xs : List V) :
    (xs.map f).toFinset = xs.toFinset.image f := by
  ext x
  simp

def transitionLiterals (x p q : V) : List (List (SAT.Literal V)) :=
  [[⟨p, false⟩, ⟨q, true⟩],
   [⟨x, false⟩, ⟨q, true⟩],
   [⟨p, true⟩, ⟨x, true⟩, ⟨q, false⟩],
   [⟨p, false⟩, ⟨x, false⟩]]

@[simp] theorem length_transitionLiterals (x p q : V) :
    (transitionLiterals x p q).length = 4 := rfl

theorem transitionLiterals_semantics (x p q : V) :
    ((transitionLiterals x p q).map List.toFinset).toFinset =
      SequentialOneCNF.transition x p q := by
  simp [transitionLiterals, SequentialOneCNF.transition]

def formulaLiterals {r : ℕ} (input : Fin r → V) (state : Fin (r + 1) → V) :
    List (List (SAT.Literal V)) :=
  [[⟨state 0, false⟩], [⟨state (Fin.last r), true⟩]] ++
    (List.ofFn (fun i : Fin r =>
      transitionLiterals (input i) (state i.castSucc) (state i.succ))).flatten

theorem formulaLiterals_semantics {r : ℕ} (input : Fin r → V)
    (state : Fin (r + 1) → V) :
    ((formulaLiterals input state).map List.toFinset).toFinset =
      SequentialOneCNF.formula input state := by
  ext C
  simp [formulaLiterals, SequentialOneCNF.formula,
    ← transitionLiterals_semantics]

theorem length_formulaLiterals {r : ℕ} (input : Fin r → V)
    (state : Fin (r + 1) → V) :
    (formulaLiterals input state).length = 4 * r + 2 := by
  simp [formulaLiterals, List.length_flatten, List.map_ofFn,
    List.sum_ofFn, Finset.sum_const] <;> omega

theorem transitionLiterals_width (x p q : V)
    (C : List (SAT.Literal V)) (hC : C ∈ transitionLiterals x p q) :
    C.length ≤ 3 := by
  simp only [transitionLiterals, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> simp

theorem transitionLiterals_nodup (x p q : V) (hpx : p ≠ x)
    (C : List (SAT.Literal V)) (hC : C ∈ transitionLiterals x p q) : C.Nodup := by
  simp only [transitionLiterals, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    simp_all [SAT.Literal.mk.injEq, ne_comm]

theorem formulaLiterals_width {r : ℕ} (input : Fin r → V)
    (state : Fin (r + 1) → V) (C : List (SAT.Literal V))
    (hC : C ∈ formulaLiterals input state) : C.length ≤ 3 := by
  simp only [formulaLiterals, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatten, List.mem_ofFn] at hC
  rcases hC with (rfl | rfl) | ⟨_, ⟨i, rfl⟩, hi⟩
  · simp
  · simp
  · exact transitionLiterals_width _ _ _ _ hi

theorem formulaLiterals_nodup {r : ℕ} (input : Fin r → V)
    (state : Fin (r + 1) → V) (hsep : ∀ i j, input i ≠ state j)
    (C : List (SAT.Literal V)) (hC : C ∈ formulaLiterals input state) : C.Nodup := by
  simp only [formulaLiterals, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatten, List.mem_ofFn] at hC
  rcases hC with (rfl | rfl) | ⟨_, ⟨i, rfl⟩, hi⟩
  · simp
  · simp
  · exact transitionLiterals_nodup _ _ _ (Ne.symm (hsep i i.castSucc)) _ hi

variable {n m : ℕ}

/-- The local sequence, before replacing variables by their numeric indices. -/
def rowLiterals (rows : Fin n → List (Fin m)) (u : Fin n) :
    List (List (SAT.Literal (SparseCoverCNF.Var rows))) :=
  formulaLiterals
    (fun i : Fin (rows u).length => Sum.inl ((rows u).get i))
    (fun j : Fin ((rows u).length + 1) => Sum.inr ⟨u, j⟩)

/-- The generated clause stream in requirement order. -/
def originalLiterals (rows : Fin n → List (Fin m)) :
    List (List (SAT.Literal (SparseCoverCNF.Var rows))) :=
  (List.ofFn (rowLiterals rows)).flatten

theorem originalLiterals_semantics (rows : Fin n → List (Fin m)) :
    ((originalLiterals rows).map List.toFinset).toFinset = SparseCoverCNF.encode rows := by
  ext C
  simp [originalLiterals, SparseCoverCNF.encode, ← formulaLiterals_semantics,
    SparseCoverCNF.localFormula, rowLiterals]

theorem length_originalLiterals (rows : Fin n → List (Fin m)) :
    (originalLiterals rows).length =
      4 * ExplicitCNFIndices.incidenceCount rows + 2 * n := by
  simp [originalLiterals, rowLiterals, List.length_flatten, List.map_ofFn,
    List.sum_ofFn, length_formulaLiterals, ExplicitCNFIndices.incidenceCount,
    Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

theorem originalLiterals_nodup (rows : Fin n → List (Fin m))
    (C : List (SAT.Literal (SparseCoverCNF.Var rows)))
    (hC : C ∈ originalLiterals rows) : C.Nodup := by
  simp only [originalLiterals, List.mem_flatten, List.mem_ofFn] at hC
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hC
  exact formulaLiterals_nodup _ _ (fun _ _ => Sum.inl_ne_inr) _ hu

/-- Literal lists with the explicit original/prefix-counter numbering. -/
def literals (rows : Fin n → List (Fin m)) :
    List (List (SAT.Literal (Fin (ExplicitCNFIndices.variableCount rows)))) :=
  (originalLiterals rows).map
    (List.map (SparseCoverCNF.renameLiteral (ExplicitCNFIndices.variableEquiv rows)))

theorem literals_semantics (rows : Fin n → List (Fin m)) :
    ((literals rows).map List.toFinset).toFinset = ExplicitCNFIndices.encode rows := by
  rw [ExplicitCNFIndices.encode, ← originalLiterals_semantics]
  ext C
  simp [literals, SparseCoverCNF.rename, SparseCoverCNF.renameClause,
    toFinset_map_eq]

theorem length_literals (rows : Fin n → List (Fin m)) :
    (literals rows).length = 4 * ExplicitCNFIndices.incidenceCount rows + 2 * n := by
  simpa [literals] using length_originalLiterals rows

theorem literals_width (rows : Fin n → List (Fin m))
    (C : List (SAT.Literal (Fin (ExplicitCNFIndices.variableCount rows))))
    (hC : C ∈ literals rows) : C.length ≤ 3 := by
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  simp only [originalLiterals, List.mem_flatten, List.mem_ofFn] at hD
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hD
  simpa using formulaLiterals_width _ _ _ hu

theorem literals_nodup (rows : Fin n → List (Fin m))
    (C : List (SAT.Literal (Fin (ExplicitCNFIndices.variableCount rows))))
    (hC : C ∈ literals rows) : C.Nodup := by
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  apply (originalLiterals_nodup rows D hD).map
  intro a b hab
  rcases a with ⟨av, ap⟩
  rcases b with ⟨bv, bp⟩
  simp only [SparseCoverCNF.renameLiteral, SAT.Literal.mk.injEq] at hab ⊢
  exact ⟨(ExplicitCNFIndices.variableEquiv rows).injective hab.1, hab.2⟩

/-- Literal-code fields ready for the canonical ordering stage. -/
def codes (rows : Fin n → List (Fin m)) : List (List ℕ) :=
  (literals rows).map (List.map Encoding.literalCode)

theorem codes_semantics (rows : Fin n → List (Fin m)) :
    ((codes rows).map List.toFinset).toFinset =
      (ExplicitCNFIndices.encode rows).image (fun C => C.image Encoding.literalCode) := by
  rw [← literals_semantics]
  ext C
  simp [codes, toFinset_map_eq]

theorem length_codes (rows : Fin n → List (Fin m)) :
    (codes rows).length = 4 * ExplicitCNFIndices.incidenceCount rows + 2 * n := by
  simpa [codes] using length_literals rows

theorem codes_width (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ codes rows) : C.length ≤ 3 := by
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  simpa using literals_width rows D hD

theorem codes_nodup (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ codes rows) : C.Nodup := by
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact (literals_nodup rows D hD).map Encoding.literalCode_injective

theorem mem_codes_lt (rows : Fin n → List (Fin m)) (C : List ℕ)
    (hC : C ∈ codes rows) (k : ℕ) (hk : k ∈ C) :
    k < 2 * ExplicitCNFIndices.variableCount rows := by
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hC
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hk
  exact Encoding.literalCode_lt l

end Sudoku.ExplicitCNFClauses

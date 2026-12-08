import Sudoku.SudokuInputIndices
import Sudoku.ExplicitCNFIndices
import Sudoku.SparseCoverApplication

/-!
Executable incidence rows for an explicitly ordered candidate family.
Four requirements per placement give exactly four incidences per original
SAT variable, independently of clue compatibility or whether the family has
been reduced by a sparsifier. These are concrete representation and semantic
bounds, not a machine running-time assertion.
-/

namespace Sudoku.ExplicitSudokuRows

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {b : ℕ}

/-- Each row contains the compact indices of the candidate records incident
to that requirement. The ordering is the candidate-record order. -/
def rows (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) : List (Fin es.length) :=
  (List.finRange es.length).filter fun j => decide (u ∈ InputIndices.scope (es.get j))

@[simp] theorem mem_rows (es : List (Candidate b)) (u : Fin (4 * b ^ 4))
    (j : Fin es.length) : j ∈ rows es u ↔ u ∈ InputIndices.scope (es.get j) := by
  simp [rows]

theorem rows_nodup (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) :
    (rows es u).Nodup := (List.nodup_finRange _).filter _

@[simp] theorem mem_rows_requirement (es : List (Candidate b)) (u : Requirement b)
    (j : Fin es.length) :
    j ∈ rows es (InputIndices.requirementEquiv b u) ↔ u ∈ candidateEdge (es.get j) := by
  simp

theorem rows_toFinset (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) :
    (rows es u).toFinset = Finset.univ.filter (fun j => u ∈ InputIndices.scope (es.get j)) := by
  ext j
  simp

theorem rows_length (es : List (Candidate b)) (u : Fin (4 * b ^ 4)) :
    (rows es u).length =
      (Finset.univ.filter (fun j => u ∈ InputIndices.scope (es.get j))).card := by
  rw [← rows_toFinset, List.toFinset_card_of_nodup (rows_nodup es u)]

/-- Double counting uses four distinct requirement indices for each record. -/
theorem sum_rows_length (es : List (Candidate b)) :
    (∑ u : Fin (4 * b ^ 4), (rows es u).length) = 4 * es.length := by
  calc
    _ = ∑ u : Fin (4 * b ^ 4), ∑ j : Fin es.length,
        if u ∈ InputIndices.scope (es.get j) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [rows_length]
      exact (Finset.sum_boole
        (fun j : Fin es.length => u ∈ InputIndices.scope (es.get j)) Finset.univ).symm
    _ = ∑ j : Fin es.length, ∑ u : Fin (4 * b ^ 4),
        if u ∈ InputIndices.scope (es.get j) then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ j : Fin es.length, (InputIndices.scope (es.get j)).toFinset.card := by
      apply Finset.sum_congr rfl
      intro j _
      have hsum (s : Finset (Fin (4 * b ^ 4))) :
          (∑ u : Fin (4 * b ^ 4), if u ∈ s then (1 : ℕ) else 0) = s.card := by simp
      simpa only [List.mem_toFinset] using hsum (InputIndices.scope (es.get j)).toFinset
    _ = 4 * es.length := by
      have hcard (j : Fin es.length) :
          (InputIndices.scope (es.get j)).toFinset.card = 4 := by
        rw [List.toFinset_card_of_nodup (InputIndices.scope_nodup _)]
        exact InputIndices.scope_length _
      calc
        _ = ∑ _j : Fin es.length, (4 : ℕ) := Finset.sum_congr rfl (fun j _ => hcard j)
        _ = 4 * es.length := by simp [Nat.mul_comm]

/-- Counter variables are allocated by explicit prefix sums over these rows. -/
def formula (es : List (Candidate b)) :
    SAT.CNF (Fin (ExplicitCNFIndices.variableCount (rows es))) :=
  ExplicitCNFIndices.encode (rows es)

@[simp] theorem incidenceCount_rows (es : List (Candidate b)) :
    ExplicitCNFIndices.incidenceCount (rows es) = 4 * es.length :=
  sum_rows_length es

@[simp] theorem variableCount_rows (es : List (Candidate b)) :
    ExplicitCNFIndices.variableCount (rows es) = 5 * es.length + 4 * b ^ 4 := by
  rw [ExplicitCNFIndices.variableCount_eq, incidenceCount_rows]
  omega

theorem formula_width (es : List (Candidate b)) : SAT.WidthAtMost 3 (formula es) :=
  ExplicitCNFIndices.width_encode _

theorem formula_card_le (es : List (Candidate b)) :
    (formula es).card ≤ 16 * es.length + 8 * b ^ 4 := by
  calc
    (formula es).card ≤ 4 * (4 * es.length) + 2 * (4 * b ^ 4) := by
      simpa [formula] using ExplicitCNFIndices.card_encode_le (rows es)
    _ = 16 * es.length + 8 * b ^ 4 := by ring

/-- No repeated list entry is introduced while constructing an incidence row,
so uniqueness by row position is equivalent to uniqueness by candidate index. -/
theorem row_unique_iff (es : List (Candidate b)) (u : Fin (4 * b ^ 4))
    (x : Fin es.length → Bool) :
    (∃! i : Fin (rows es u).length, x ((rows es u).get i) = true) ↔
      ∃! j : Fin es.length, u ∈ InputIndices.scope (es.get j) ∧ x j = true := by
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨(rows es u).get i, ⟨?_, hi⟩, ?_⟩
    · exact (mem_rows es u _).mp (List.get_mem _ _)
    · intro j hj
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((mem_rows es u j).mpr hj.1)
      have hkx : x ((rows es u).get k) = true := by
        rw [hk]
        exact hj.2
      exact hk.symm.trans (congrArg (rows es u).get (huniq k hkx))
  · rintro ⟨j, hj, huniq⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_rows es u j).mpr hj.1)
    refine ⟨i, ?_, ?_⟩
    · change x ((rows es u).get i) = true
      rw [hi]
      exact hj.2
    · intro k hk
      apply (rows_nodup es u).injective_get
      rw [hi]
      exact huniq _ ⟨(mem_rows es u _).mp (List.get_mem _ _), hk⟩

/-- The compiled CNF selects exactly one candidate record per Sudoku
requirement. Candidate records may already have been sparsified. -/
theorem formula_satisfiable_iff (es : List (Candidate b)) :
    SAT.Satisfiable (formula es) ↔
      ∃ x : Fin es.length → Bool, ∀ u : Requirement b,
        ∃! j : Fin es.length, u ∈ candidateEdge (es.get j) ∧ x j = true := by
  rw [formula, ExplicitCNFIndices.satisfiable_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun u => ?_⟩
    simpa using (row_unique_iff es (InputIndices.requirementEquiv b u) x).mp
      (hx (InputIndices.requirementEquiv b u))
  · rintro ⟨x, hx⟩
    refine ⟨x, fun u => (row_unique_iff es u x).mpr ?_⟩
    obtain ⟨v, rfl⟩ := (InputIndices.requirementEquiv b).surjective u
    simpa using hx v

/-- The semantic family represented by a list of candidate records. -/
def available (es : List (Candidate b)) : Finset (Finset (Requirement b)) :=
  es.toFinset.image candidateEdge

/-- Explicit list lookup gives the bridge between compact candidate indices
and the semantic family. No chosen finite-type enumeration is needed. -/
def edgeEquiv (es : List (Candidate b)) (hnd : es.Nodup) :
    Fin es.length ≃ SparseCoverApplication.SetId (available es) :=
  (finCongr (List.length_map (as := es) candidateEdge).symm).trans
    (((hnd.map SetCoverReduction.candidateEdge_injective).getEquiv
      (es.map candidateEdge)).trans
      (Equiv.subtypeEquivRight (fun s => by simp [available])))

@[simp] theorem edgeEquiv_val (es : List (Candidate b)) (hnd : es.Nodup)
    (j : Fin es.length) : (edgeEquiv es hnd j).val = candidateEdge (es.get j) := by
  simp [edgeEquiv, List.Nodup.getEquiv]

theorem available_subset (board : Board b) (es : List (Candidate b))
    (hc : ∀ e ∈ es, Compatible board e) :
    available es ⊆ SetCoverReduction.setFamily board := by
  intro s hs
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨e, by simpa using hc e (by simpa using he), rfl⟩

/-- The explicitly numbered formula decides whether this retained family
still contains a Sudoku completion. -/
theorem formula_restricted_correct (board : Board b) (es : List (Candidate b))
    (hnd : es.Nodup) (hc : ∀ e ∈ es, Compatible board e) :
    SAT.Satisfiable (formula es) ↔
      SparseCoverApplication.RestrictedSolution board (available es) := by
  rw [formula_satisfiable_iff,
    ← SparseCoverApplication.exactSelection_iff_restrictedSolution board (available es)
      (available_subset board es hc)]
  let e := edgeEquiv es hnd
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun s => x (e.symm s), fun u => ?_⟩
    exact (e.existsUnique_congr (fun j => by simp [e])).mp (hx u)
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x (e j), fun u => ?_⟩
    exact (e.existsUnique_congr (fun j => by simp [e])).mpr (hx u)

/-- The complete explicit candidate list has exactly the semantic compatible
family used in the original Set Cover reduction. -/
@[simp] theorem available_candidates (board : Board b) :
    available (InputIndices.candidates board) = SetCoverReduction.setFamily board := by
  simp [available, SetCoverReduction.setFamily]

/-- Full Sudoku correctness for the computable coordinate-indexed CNF. -/
theorem full_formula_correct (board : Board b) :
    SAT.Satisfiable (formula (InputIndices.candidates board)) ↔
      ∃ f : Completion b, IsSolution board f := by
  rw [formula_restricted_correct board _ (InputIndices.candidates_nodup board)
    (fun e he => (InputIndices.mem_candidates board e).mp he), available_candidates,
    ← SparseCoverApplication.formulaFin_satisfiable_iff board _ (Finset.Subset.refl _)]
  exact SparseCoverApplication.full_formula_correct board

/-- Sparse families preserve constant clause density under explicit indexing. -/
theorem formula_card_le_four_variables (es : List (Candidate b)) :
    (formula es).card ≤ 4 * ExplicitCNFIndices.variableCount (rows es) := by
  have hv := variableCount_rows es
  have h := formula_card_le es
  omega

/-- A retained family is enumerated in arithmetic candidate order. The
sparsifier supplies only its retained sets, never a new enumeration oracle. -/
def retained (board : Board b) (family : Finset (Finset (Requirement b))) :
    List (Candidate b) :=
  (InputIndices.candidates board).filter fun e => decide (candidateEdge e ∈ family)

@[simp] theorem mem_retained (board : Board b)
    (family : Finset (Finset (Requirement b))) (e : Candidate b) :
    e ∈ retained board family ↔ Compatible board e ∧ candidateEdge e ∈ family := by
  simp [retained]

theorem retained_nodup (board : Board b) (family : Finset (Finset (Requirement b))) :
    (retained board family).Nodup := (InputIndices.candidates_nodup board).filter _

@[simp] theorem available_retained (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    available (retained board family) = family := by
  ext s
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact ((mem_retained board family e).mp (by simpa using he)).2
  · intro hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hf hs)
    refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
    exact List.mem_toFinset.mpr ((mem_retained board family e).mpr
      ⟨(mem_compatibleCandidates board e).mp he, hs⟩)

/-- The compact original-variable count is precisely the retained-set count. -/
@[simp] theorem retained_length (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    (retained board family).length = family.card := by
  calc
    _ = (retained board family).toFinset.card :=
      (List.toFinset_card_of_nodup (retained_nodup board family)).symm
    _ = (available (retained board family)).card :=
      (Finset.card_image_of_injective _ SetCoverReduction.candidateEdge_injective).symm
    _ = family.card := by rw [available_retained board family hf]

/-- End-to-end semantic bridge from a sparsifier's retained family to the
fully arithmetic, computable finite CNF. -/
theorem retained_formula_correct (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    SAT.Satisfiable (formula (retained board family)) ↔
      SparseCoverApplication.RestrictedSolution board family := by
  rw [formula_restricted_correct board _ (retained_nodup board family)
    (fun e he => ((mem_retained board family e).mp he).1), available_retained board family hf]

@[simp] theorem retained_variableCount (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    ExplicitCNFIndices.variableCount (rows (retained board family)) =
      5 * family.card + 4 * b ^ 4 := by
  rw [variableCount_rows, retained_length board family hf]

theorem retained_formula_card_le (board : Board b)
    (family : Finset (Finset (Requirement b)))
    (hf : family ⊆ SetCoverReduction.setFamily board) :
    (formula (retained board family)).card ≤ 16 * family.card + 8 * b ^ 4 := by
  simpa [retained_length board family hf] using formula_card_le (retained board family)

end Sudoku.ExplicitSudokuRows

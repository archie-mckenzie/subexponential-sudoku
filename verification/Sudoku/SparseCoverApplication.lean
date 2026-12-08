import Sudoku.SetCoverReduction
import Sudoku.SparseCoverCNF

/-!
# Sparse exact-cover instances for Sudoku

A restricted family retains the original requirement universe, including any
requirement with no incident set. Exactly-one assignments are equivalent to
Sudoku completions whose placements belong to that family.
-/

namespace Sudoku.SparseCoverApplication

open SetCoverReduction
open OAI.Algorithms.SubexponentialSAT

noncomputable section

variable {b : ℕ}

abbrev SetId (available : Finset (Finset (Requirement b))) := ↥available

/-- The row for a requirement lists every retained incident set exactly once. -/
def incidence (available : Finset (Finset (Requirement b))) (u : Requirement b) :
    Finset (SetId available) := by
  classical
  exact Finset.univ.filter (fun s => u ∈ s.val)

def rows (available : Finset (Finset (Requirement b))) (u : Requirement b) :
    List (SetId available) := (incidence available u).toList

@[simp] theorem mem_rows (available : Finset (Finset (Requirement b)))
    (u : Requirement b) (s : SetId available) :
    s ∈ rows available u ↔ u ∈ s.val := by
  classical
  simp [rows, incidence]

def ExactSelection (available : Finset (Finset (Requirement b)))
    (x : SetId available → Bool) : Prop :=
  ∀ u : Requirement b, ∃! s : SetId available, u ∈ s.val ∧ x s = true

def RestrictedSolution (board : Board b) (available : Finset (Finset (Requirement b))) : Prop :=
  ∃ f : Completion b, IsSolution board f ∧
    ∀ e ∈ candidateSet f, candidateEdge e ∈ available

theorem row_exact_iff (available : Finset (Finset (Requirement b)))
    (x : SetId available → Bool) (u : Requirement b) :
    (∃! i : Fin (rows available u).length, x ((rows available u).get i) = true) ↔
      ∃! s : SetId available, u ∈ s.val ∧ x s = true := by
  classical
  constructor
  · rintro ⟨i, hi, huniq⟩
    refine ⟨(rows available u).get i, ⟨?_, hi⟩, ?_⟩
    · exact (mem_rows available u _).mp (List.get_mem _ _)
    · intro s hs
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((mem_rows available u s).mpr hs.1)
      have hjx : x ((rows available u).get j) = true := by simpa only [hj] using hs.2
      have he := huniq j hjx
      exact hj.symm.trans (congrArg (rows available u).get he)
  · rintro ⟨s, hs, huniq⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_rows available u s).mpr hs.1)
    refine ⟨i, ?_, ?_⟩
    · simpa only [hi] using hs.2
    · intro j hj
      have he := huniq ((rows available u).get j)
        ⟨(mem_rows available u _).mp (List.get_mem _ _), hj⟩
      exact (Finset.nodup_toList _).get_inj_iff.mp (he.trans hi.symm)

theorem row_assignments_iff (available : Finset (Finset (Requirement b))) :
    (∃ x : SetId available → Bool, ∀ u : Requirement b,
      ∃! i : Fin (rows available u).length, x ((rows available u).get i) = true) ↔
        ∃ x, ExactSelection available x := by
  simp only [ExactSelection, row_exact_iff]

/-- Four incidences per retained set, independently of sparsification. -/
theorem sum_row_lengths (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (∑ u : Requirement b, (rows available u).length) = 4 * available.card := by
  classical
  calc
    _ = ∑ u : Requirement b, ∑ s : SetId available,
        if u ∈ s.val then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [rows, Finset.length_toList, incidence]
      exact (Finset.sum_boole (fun s : SetId available => u ∈ s.val) Finset.univ).symm
    _ = ∑ s : SetId available, ∑ u : Requirement b,
        if u ∈ s.val then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ s : SetId available, s.val.card := by simp
    _ = ∑ _s : SetId available, (4 : ℕ) := by
      apply Finset.sum_congr rfl
      intro s _
      exact setFamily_set_card board s.val (havailable s.property)
    _ = 4 * available.card := by simp [Nat.mul_comm]

/-- An exact selection in a subfamily decodes to an ordinary Sudoku completion.
Conversely every retained completion supplies an exact selection. -/
theorem exactSelection_iff_restrictedSolution (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (∃ x, ExactSelection available x) ↔ RestrictedSolution board available := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let chosen := (compatibleCandidates board).filter (fun e =>
      ∃ he : candidateEdge e ∈ available, x ⟨candidateEdge e, he⟩ = true)
    have hexact : IsExactCover board chosen := by
      apply (isExactCover_iff_unique board chosen).mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro u
      obtain ⟨s, hsu, hunique⟩ := hx u
      obtain ⟨e, he, hes⟩ := Finset.mem_image.mp (havailable s.property)
      have hea : candidateEdge e ∈ available := hes ▸ s.property
      have hxe : x ⟨candidateEdge e, hea⟩ = true := by
        have hs : (⟨candidateEdge e, hea⟩ : SetId available) = s := Subtype.ext hes
        simpa only [hs] using hsu.2
      refine ⟨e, ⟨Finset.mem_filter.mpr ⟨he, hea, hxe⟩, ?_⟩, ?_⟩
      · simpa only [hes] using hsu.1
      · intro e' he'
        obtain ⟨hea', hxe'⟩ := (Finset.mem_filter.mp he'.1).2
        have hs := hunique ⟨candidateEdge e', hea'⟩ ⟨he'.2, hxe'⟩
        exact candidateEdge_injective ((congrArg Subtype.val hs).trans hes.symm)
    refine ⟨completionOfCover board chosen hexact,
      completionOfCover_isSolution board chosen hexact, ?_⟩
    intro e he
    rw [candidateSet_completionOfCover] at he
    exact ((Finset.mem_filter.mp he).2).choose
  · rintro ⟨f, hf, hretained⟩
    let x : SetId available → Bool := fun s =>
      decide (s.val ∈ (candidateSet f).image candidateEdge)
    refine ⟨x, ?_⟩
    intro u
    obtain ⟨e, he, hunique⟩ :=
      ((isExactCover_iff_unique board _).mp
        ((candidateSet_isExactCover_iff board f).mpr hf)).2 u
    refine ⟨⟨candidateEdge e, hretained e he.1⟩, ⟨he.2, ?_⟩, ?_⟩
    · simp only [x, decide_eq_true_eq]
      exact Finset.mem_image.mpr ⟨e, he.1, rfl⟩
    · intro s hs
      have hsm : s.val ∈ (candidateSet f).image candidateEdge := by
        simpa only [x, decide_eq_true_eq] using hs.2
      obtain ⟨e', he', hes⟩ := Finset.mem_image.mp hsm
      have heu : u ∈ candidateEdge e' := by simpa only [hes] using hs.1
      have heq := hunique e' ⟨he', heu⟩
      exact Subtype.ext (hes.symm.trans (congrArg candidateEdge heq))

/-- A container has a cover within the Sudoku budget exactly when it retains
a completion. This is the interface needed by a decision sparsifier. -/
theorem boundedCover_iff_restrictedSolution (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
      ∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s) ↔
        RestrictedSolution board available := by
  classical
  constructor
  · rintro ⟨chosen, hchosen, hcard, hcover⟩
    have hc : chosen ⊆ setFamily board := hchosen.trans havailable
    have hone (u : Requirement b) : 1 ≤ (rows chosen u).length := by
      obtain ⟨s, hs, hus⟩ := hcover u
      have hm : (⟨s, hs⟩ : SetId chosen) ∈ incidence chosen u := by
        simp [incidence, hus]
      simpa only [rows, Finset.length_toList] using
        (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨⟨s, hs⟩, hm⟩))
    have hupper : (∑ u : Requirement b, (rows chosen u).length) ≤
        ∑ _u : Requirement b, (1 : ℕ) := by
      rw [sum_row_lengths board chosen hc]
      simpa [card_requirement] using Nat.mul_le_mul_left 4 hcard
    have heq : (∑ _u : Requirement b, (1 : ℕ)) =
        ∑ u : Requirement b, (rows chosen u).length :=
      Nat.le_antisymm (Finset.sum_le_sum (fun u _ => hone u)) hupper
    have hlen (u : Requirement b) : (rows chosen u).length = 1 :=
      ((Finset.sum_eq_sum_iff_of_le (fun v _ => hone v)).mp heq u
        (Finset.mem_univ u)).symm
    have hmodel : ∃ x, ExactSelection chosen x := by
      apply (row_assignments_iff chosen).mp
      refine ⟨fun _ => true, ?_⟩
      intro u
      refine ⟨⟨0, by have := hlen u; omega⟩, rfl, ?_⟩
      intro i _
      apply Fin.ext
      have hi := i.isLt
      have := hlen u
      change i.val = 0
      omega
    obtain ⟨f, hf, hretained⟩ :=
      (exactSelection_iff_restrictedSolution board chosen hc).mp hmodel
    exact ⟨f, hf, fun e he => hchosen (hretained e he)⟩
  · rintro ⟨f, hf, hretained⟩
    let chosen := (candidateSet f).image candidateEdge
    have hsmall := smallCover_image board (candidateSet f)
      ((isExactCover_iff_smallCover board _).mp
        ((candidateSet_isExactCover_iff board f).mpr hf))
    refine ⟨chosen, ?_, hsmall.2.2, hsmall.2.1⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact hretained e he

/-- A concrete width-three formula for the retained candidate sets. -/
def formula (available : Finset (Finset (Requirement b))) :
    SAT.CNF (SparseCoverCNF.Var (rows available)) :=
  SparseCoverCNF.encode (rows available)

/-- The same formula with consecutive finite variable names. -/
def formulaFin (available : Finset (Finset (Requirement b))) :
    SAT.CNF (Fin (Fintype.card (SparseCoverCNF.Var (rows available)))) :=
  SparseCoverCNF.encodeFin (rows available)

theorem formula_satisfiable_iff (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    SAT.Satisfiable (formula available) ↔ RestrictedSolution board available := by
  rw [formula, SparseCoverCNF.satisfiable_iff, row_assignments_iff,
    exactSelection_iff_restrictedSolution board available havailable]

theorem formulaFin_satisfiable_iff (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    SAT.Satisfiable (formulaFin available) ↔ RestrictedSolution board available := by
  rw [formulaFin, SparseCoverCNF.satisfiable_encodeFin_iff]
  exact formula_satisfiable_iff board available havailable

/-- This equivalence composes directly with preservation of a budgeted cover
by a Set Cover sparsifier. No SAT decision oracle is assumed. -/
theorem formulaFin_satisfiable_iff_boundedCover (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    SAT.Satisfiable (formulaFin available) ↔
      ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
        ∀ u : Requirement b, ∃ s ∈ chosen, u ∈ s :=
  (formulaFin_satisfiable_iff board available havailable).trans
    (boundedCover_iff_restrictedSolution board available havailable).symm

theorem formula_width (available : Finset (Finset (Requirement b))) :
    SAT.WidthAtMost 3 (formula available) := SparseCoverCNF.width_encode _

theorem formulaFin_width (available : Finset (Finset (Requirement b))) :
    SAT.WidthAtMost 3 (formulaFin available) := SparseCoverCNF.width_encodeFin _

/-- Every retained set contributes one original variable and four incidence
variables; every requirement contributes one endpoint variable. -/
theorem formula_variable_count (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    Fintype.card (SparseCoverCNF.Var (rows available)) =
      5 * available.card + 4 * b ^ 4 := by
  rw [SparseCoverCNF.card_var_expanded, sum_row_lengths board available havailable,
    card_requirement]
  simp only [SetId, Fintype.card_coe]
  omega

theorem formula_variable_bounds (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) (M : ℕ) (hm : available.card ≤ M) :
    4 * b ^ 4 ≤ Fintype.card (SparseCoverCNF.Var (rows available)) ∧
      Fintype.card (SparseCoverCNF.Var (rows available)) ≤ 5 * M + 4 * b ^ 4 := by
  rw [formula_variable_count board available havailable]
  omega

theorem formula_clause_count_le (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (formula available).card ≤ 16 * available.card + 8 * b ^ 4 := by
  have h := SparseCoverCNF.card_encode_le_expanded (rows available)
  rw [sum_row_lengths board available havailable, card_requirement] at h
  dsimp only [formula]
  omega

theorem formulaFin_clause_count_le (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (formulaFin available).card ≤ 16 * available.card + 8 * b ^ 4 := by
  have h := SparseCoverCNF.card_encodeFin_le (rows available)
  rw [sum_row_lengths board available havailable, card_requirement] at h
  dsimp only [formulaFin]
  omega

/-- The resulting CNF has constant clause density in its own variable count,
which also controls the upstream formula bit-length bound. -/
theorem formulaFin_clause_count_le_four_variables (board : Board b)
    (available : Finset (Finset (Requirement b)))
    (havailable : available ⊆ setFamily board) :
    (formulaFin available).card ≤
      4 * Fintype.card (SparseCoverCNF.Var (rows available)) := by
  have hv := formula_variable_count board available havailable
  have h := formulaFin_clause_count_le board available havailable
  omega

theorem full_formula_correct (board : Board b) :
    SAT.Satisfiable (formulaFin (setFamily board)) ↔
      ∃ f : Completion b, IsSolution board f := by
  rw [formulaFin_satisfiable_iff_boundedCover board _ (Finset.Subset.refl _),
    hasSolution_iff_setCover]
  constructor
  · rintro ⟨chosen, hs, hcard, hcover⟩
    exact ⟨chosen, hs, hcover, hcard⟩
  · rintro ⟨chosen, hs, hcover, hcard⟩
    exact ⟨chosen, hs, hcard, hcover⟩

end

end Sudoku.SparseCoverApplication

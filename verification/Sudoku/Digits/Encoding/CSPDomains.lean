import Sudoku.SparsifiedSudoku

/-! The cell domains of a concrete edge container. The proof counts every retained
placement once, even when several cells have empty or singleton domains. -/

namespace Sudoku.BinaryCSP

open SetCoverReduction

variable {b : ℕ}

/-- The placements whose four-element edges survive a container. -/
def placements (C : Finset (Finset (Requirement b))) : Finset (Candidate b) :=
  Finset.univ.filter fun p => candidateEdge p ∈ C

@[simp] theorem mem_placements (C : Finset (Finset (Requirement b))) (p : Candidate b) :
    p ∈ placements C ↔ candidateEdge p ∈ C := by simp [placements]

/-- The distinct symbols retained at a particular cell. -/
def domain (C : Finset (Finset (Requirement b))) (c : Cell b) : Finset (Symbol b) :=
  Finset.univ.filter fun s => candidateEdge (c, s) ∈ C

@[simp] theorem mem_domain (C : Finset (Finset (Requirement b))) (c : Cell b) (s : Symbol b) :
    s ∈ domain C c ↔ candidateEdge (c, s) ∈ C := by simp [domain]

theorem placements_card (board : Board b) (C : Finset (Finset (Requirement b)))
    (hC : C ⊆ setFamily board) : (placements C).card = C.card := by
  have himage : (placements C).image candidateEdge = C := by
    ext edge
    constructor
    · rintro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact (mem_placements ..).mp hp
    · intro he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hC he)
      exact Finset.mem_image.mpr ⟨p, (mem_placements ..).mpr he, rfl⟩
  exact (Finset.card_image_of_injective _ candidateEdge_injective).symm.trans (congrArg Finset.card himage)

theorem domain_card_sum (board : Board b) (C : Finset (Finset (Requirement b)))
    (hC : C ⊆ setFamily board) : ∑ c, (domain C c).card = C.card := by
  calc
    _ = ∑ c : Cell b, ∑ s : Symbol b, if candidateEdge (c,s) ∈ C then 1 else 0 := by
      simp [domain]
    _ = ∑ p : Candidate b, if candidateEdge p ∈ C then 1 else 0 :=
      (Fintype.sum_prod_type (fun p : Candidate b => if candidateEdge p ∈ C then (1 : ℕ) else 0)).symm
    _ = (placements C).card := by simp [placements]
    _ = _ := placements_card board C hC

theorem restricted_iff_retained (board : Board b) (C : Finset (Finset (Requirement b))) :
    SparseCoverApplication.RestrictedSolution board C ↔
      ∃ f : Completion b, IsSolution board f ∧ ∀ c, f c ∈ domain C c := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun c => (mem_domain ..).mpr (h (c, f c) (by simp))⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    rintro ⟨c, s⟩ hs
    have he : f c = s := (mem_candidateSet ..).mp hs
    subst s
    exact (mem_domain ..).mp (h c)

theorem branches_iff_retained (board : Board b) (ell : ℕ) (hpos : 0 < ell) (hle : ell ≤ b ^ 4) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ C ∈ SparsifiedSudoku.containers board ell,
        ∃ f : Completion b, IsSolution board f ∧ ∀ c, f c ∈ domain C c := by
  rw [SparsifiedSudoku.solution_iff_some_formula board ell hpos hle]
  apply exists_congr
  intro C
  apply and_congr_right
  intro hC
  exact (SparseCoverApplication.formulaFin_satisfiable_iff board C
    ((SparsifiedSudoku.container_bounds board ell hpos hle).2 C hC).1).trans
    (restricted_iff_retained board C)

end Sudoku.BinaryCSP

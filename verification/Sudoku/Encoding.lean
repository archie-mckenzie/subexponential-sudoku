import Sudoku.Basic

/-! The exact-cover encoding is equivalent to the independent row, column,
and block definition of Sudoku solutions. -/

namespace Sudoku

noncomputable section

attribute [local instance] Classical.propDecidable

def candidateSet {b : ℕ} (f : Completion b) : Finset (Candidate b) :=
  Finset.univ.image (fun cell => (cell, f cell))

@[simp] theorem mem_candidateSet {b : ℕ} (f : Completion b) (a : Candidate b) :
    a ∈ candidateSet f ↔ f a.1 = a.2 := by
  simp [candidateSet, Prod.ext_iff]

theorem candidateSet_card {b : ℕ} (f : Completion b) :
    (candidateSet f).card = Fintype.card (Cell b) := by
  rw [candidateSet, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro a c h
    exact congrArg Prod.fst h

theorem candidateSet_injective {b : ℕ} : Function.Injective (@candidateSet b) := by
  intro f g h
  funext cell
  have hm : (cell, f cell) ∈ candidateSet g := by rw [← h]; simp
  exact (mem_candidateSet g _).mp hm |>.symm

def IsExactCover {b : ℕ} (board : Board b) (selected : Finset (Candidate b)) : Prop :=
  selected ⊆ compatibleCandidates board ∧
  ∀ req, (selected.filter fun a => req ∈ candidateEdge a).card = 1

private theorem filter_card_one_iff {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = 1 ↔ ∃! a, a ∈ s ∧ p a := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ s.filter p := by rw [ha]; simp
      exact Finset.mem_filter.mp this
    · intro c hc
      have : c ∈ s.filter p := Finset.mem_filter.mpr hc
      simpa [ha] using this
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, Finset.ext fun c => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hc => hu c hc, fun hc => hc ▸ ha⟩

theorem isExactCover_iff_unique {b : ℕ} (board : Board b)
    (selected : Finset (Candidate b)) :
    IsExactCover board selected ↔ selected ⊆ compatibleCandidates board ∧
      ∀ req, ∃! a, a ∈ selected ∧ req ∈ candidateEdge a := by
  simp only [IsExactCover, filter_card_one_iff]

private theorem unique_row_iff {b : ℕ} (f : Completion b) (r : Row b) (s : Symbol b) :
    (∃! a : Candidate b, f a.1 = a.2 ∧ r = a.1.1 ∧ s = a.2) ↔
      ∃! c, f (r, c) = s := by
  constructor
  · rintro ⟨⟨⟨r', c⟩, s'⟩, ⟨hg, hr, hs⟩, hu⟩
    dsimp at hg hr hs
    subst r'
    subst s'
    refine ⟨c, hg, fun c' hc => ?_⟩
    exact congrArg (fun a : Candidate b => a.1.2) (hu ((r, c'), s) ⟨hc, rfl, rfl⟩)
  · rintro ⟨c, hc, hu⟩
    refine ⟨((r, c), s), ⟨hc, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨r', c'⟩, s'⟩ ⟨hg, hr, hs⟩
    dsimp at hg hr hs
    subst r'
    subst s'
    have := hu c' hg
    subst c'
    rfl

private theorem unique_col_iff {b : ℕ} (f : Completion b) (c : Col b) (s : Symbol b) :
    (∃! a : Candidate b, f a.1 = a.2 ∧ c = a.1.2 ∧ s = a.2) ↔
      ∃! r, f (r, c) = s := by
  constructor
  · rintro ⟨⟨⟨r, c'⟩, s'⟩, ⟨hg, hc, hs⟩, hu⟩
    dsimp at hg hc hs
    subst c'
    subst s'
    refine ⟨r, hg, fun r' hr => ?_⟩
    exact congrArg (fun a : Candidate b => a.1.1) (hu ((r', c), s) ⟨hr, rfl, rfl⟩)
  · rintro ⟨r, hr, hu⟩
    refine ⟨((r, c), s), ⟨hr, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨r', c'⟩, s'⟩ ⟨hg, hc, hs⟩
    dsimp at hg hc hs
    subst c'
    subst s'
    have := hu r' hg
    subst r'
    rfl

private theorem unique_block_iff {b : ℕ} (f : Completion b) (block : Coord b)
    (s : Symbol b) :
    (∃! a : Candidate b, f a.1 = a.2 ∧ block = blockOf a.1 ∧ s = a.2) ↔
      ∃! offset, f (blockCell block offset) = s := by
  constructor
  · rintro ⟨⟨cell, s'⟩, ⟨hg, hb, hs⟩, hu⟩
    dsimp at hg hb hs
    have hgs : f cell = s := hg.trans hs.symm
    refine ⟨offsetOf cell, ?_, ?_⟩
    · simpa [hb] using hgs
    · intro offset ho
      have he := hu (blockCell block offset, s) ⟨ho, by simp, rfl⟩
      simpa using congrArg (fun a : Candidate b => offsetOf a.1) he
  · rintro ⟨offset, ho, hu⟩
    refine ⟨(blockCell block offset, s), ⟨ho, by simp, rfl⟩, ?_⟩
    rintro ⟨cell, s'⟩ ⟨hg, hb, hs⟩
    dsimp at hg hb hs
    have hgs : f cell = s := hg.trans hs.symm
    have he : offsetOf cell = offset := hu (offsetOf cell) (by simpa [hb] using hgs)
    apply Prod.ext
    · calc
        cell = blockCell (blockOf cell) (offsetOf cell) := (blockCell_blockOf_offsetOf cell).symm
        _ = blockCell block offset := by rw [← hb, he]
    · exact hs.symm

theorem candidateSet_isExactCover_iff {b : ℕ} (board : Board b) (f : Completion b) :
    IsExactCover board (candidateSet f) ↔ IsSolution board f := by
  rw [isExactCover_iff_unique]
  constructor
  · rintro ⟨hallowed, hcover⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cell s hs
      have hm := hallowed (by simp : (cell, f cell) ∈ candidateSet f)
      exact (mem_compatibleCandidates board _).mp hm s hs
    · intro r s
      apply (unique_row_iff f r s).mp
      simpa only [mem_candidateSet, rowSymbol_mem_candidateEdge] using hcover (.rowSymbol r s)
    · intro c s
      apply (unique_col_iff f c s).mp
      simpa only [mem_candidateSet, colSymbol_mem_candidateEdge] using hcover (.colSymbol c s)
    · intro block s
      apply (unique_block_iff f block s).mp
      simpa only [mem_candidateSet, blockSymbol_mem_candidateEdge] using hcover (.blockSymbol block s)
  · rintro ⟨hclue, hrow, hcol, hblock⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      apply (mem_compatibleCandidates board a).mpr
      intro s hs
      exact ((mem_candidateSet f a).mp ha).symm.trans (hclue a.1 s hs)
    · intro req
      cases req with
      | cell cell =>
          refine ⟨(cell, f cell), by simp, ?_⟩
          rintro ⟨cell', s⟩ ⟨ha, he⟩
          have hc : cell = cell' := (cell_mem_candidateEdge cell _).mp he
          subst cell'
          have hs : f cell = s := (mem_candidateSet f _).mp ha
          subst s
          rfl
      | rowSymbol r s =>
          simpa only [mem_candidateSet, rowSymbol_mem_candidateEdge] using
            (unique_row_iff f r s).mpr (hrow r s)
      | colSymbol c s =>
          simpa only [mem_candidateSet, colSymbol_mem_candidateEdge] using
            (unique_col_iff f c s).mpr (hcol c s)
      | blockSymbol block s =>
          simpa only [mem_candidateSet, blockSymbol_mem_candidateEdge] using
            (unique_block_iff f block s).mpr (hblock block s)

private def coverCandidate {b : ℕ} (board : Board b) (selected : Finset (Candidate b))
    (h : IsExactCover board selected) (cell : Cell b) : Candidate b :=
  Classical.choose (((isExactCover_iff_unique board selected).mp h).2 (.cell cell))

private theorem coverCandidate_spec {b : ℕ} (board : Board b)
    (selected : Finset (Candidate b)) (h : IsExactCover board selected) (cell : Cell b) :
    coverCandidate board selected h cell ∈ selected ∧
      cell = (coverCandidate board selected h cell).1 ∧
      ∀ a ∈ selected, a.1 = cell → a = coverCandidate board selected h cell := by
  have hs := Classical.choose_spec
    (((isExactCover_iff_unique board selected).mp h).2 (.cell cell))
  refine ⟨hs.1.1, (cell_mem_candidateEdge cell _).mp hs.1.2, ?_⟩
  intro a ha hc
  exact hs.2 a ⟨ha, (cell_mem_candidateEdge cell a).mpr hc.symm⟩

def completionOfCover {b : ℕ} (board : Board b) (selected : Finset (Candidate b))
    (h : IsExactCover board selected) : Completion b :=
  fun cell => (coverCandidate board selected h cell).2

theorem candidateSet_completionOfCover {b : ℕ} (board : Board b)
    (selected : Finset (Candidate b)) (h : IsExactCover board selected) :
    candidateSet (completionOfCover board selected h) = selected := by
  ext a
  rw [mem_candidateSet]
  have hs := coverCandidate_spec board selected h a.1
  constructor
  · intro ha
    have he : coverCandidate board selected h a.1 = a :=
      Prod.ext hs.2.1.symm ha
    exact he ▸ hs.1
  · intro ha
    have he := hs.2.2 a ha rfl
    exact (congrArg Prod.snd he).symm

theorem completionOfCover_isSolution {b : ℕ} (board : Board b)
    (selected : Finset (Candidate b)) (h : IsExactCover board selected) :
    IsSolution board (completionOfCover board selected h) := by
  apply (candidateSet_isExactCover_iff board _).mp
  rwa [candidateSet_completionOfCover]

theorem isExactCover_card {b : ℕ} (board : Board b)
    (selected : Finset (Candidate b)) (h : IsExactCover board selected) :
    selected.card = Fintype.card (Cell b) := by
  rw [← candidateSet_completionOfCover board selected h, candidateSet_card]

def solutionEquivExactCover {b : ℕ} (board : Board b) :
    Solutions board ≃ {selected : Finset (Candidate b) // IsExactCover board selected} where
  toFun f := ⟨candidateSet f.val, (candidateSet_isExactCover_iff board f.val).mpr f.property⟩
  invFun s := ⟨completionOfCover board s.val s.property,
    completionOfCover_isSolution board s.val s.property⟩
  left_inv f := by
    apply Subtype.ext
    apply candidateSet_injective
    exact candidateSet_completionOfCover board _ _
  right_inv s := by
    apply Subtype.ext
    exact candidateSet_completionOfCover board _ _

theorem solutions_card_eq_exactCovers_card {b : ℕ} (board : Board b) :
    Fintype.card (Solutions board) =
      ((compatibleCandidates board).powerset.filter (fun selected =>
        selected.card = Fintype.card (Cell b) ∧
        ∀ req, (selected.filter fun a => req ∈ candidateEdge a).card = 1)).card := by
  classical
  rw [Fintype.card_congr (solutionEquivExactCover board)]
  let covers := (compatibleCandidates board).powerset.filter (fun selected =>
    selected.card = Fintype.card (Cell b) ∧
      ∀ req, (selected.filter fun a => req ∈ candidateEdge a).card = 1)
  have hm (selected : Finset (Candidate b)) : selected ∈ covers ↔ IsExactCover board selected := by
    simp only [covers, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, isExactCover_card board selected h, h.2⟩⟩
  let e : {selected : Finset (Candidate b) // IsExactCover board selected} ≃ covers :=
    { toFun := fun s => ⟨s.val, (hm s.val).mpr s.property⟩
      invFun := fun s => ⟨s.val, (hm s.val).mp s.property⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe covers)

end

end Sudoku

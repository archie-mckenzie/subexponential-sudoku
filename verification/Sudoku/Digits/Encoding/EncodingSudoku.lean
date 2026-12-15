import Sudoku.Basic

/-! Sparse per-cell lists for a binary constraint encoding of generalized Sudoku.
Two selected list entries are inconsistent exactly when distinct cells sharing
one of the three houses receive the same symbol. -/

namespace Sudoku.Frontier.Domains

variable {b : ℕ}

/-- Distinct cells in a common row, column, or block. -/
def Peer (c d : Cell b) : Prop :=
  c ≠ d ∧ (c.1 = d.1 ∨ c.2 = d.2 ∨ blockOf c = blockOf d)

instance (c d : Cell b) : Decidable (Peer c d) := by unfold Peer; infer_instance

/-- The domain values at two given positions cannot be selected together. -/
def indexConflict (domain : Cell b → List (Symbol b))
    (c : Cell b) (i : Fin (domain c).length) (d : Cell b) (j : Fin (domain d).length) : Prop :=
  Peer c d ∧ (domain c).get i = (domain d).get j

instance (domain : Cell b → List (Symbol b))
    (c : Cell b) (i : Fin (domain c).length) (d : Cell b) (j : Fin (domain d).length) :
    Decidable (indexConflict domain c i d j) := by unfold indexConflict; infer_instance

private theorem unique_fibers_iff {α : Type*} [Finite α] (g : α → α) :
    (∀ y, ∃! x, g x = y) ↔ Function.Injective g := by
  constructor
  · intro h x y hxy
    exact (h (g y)).unique hxy rfl
  · intro h y
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp h) y
    exact ⟨x, hx, fun z hz => h (hz.trans hx.symm)⟩

/-- With a full cell assignment, pairwise house inequalities suffice for all
three uniqueness-and-existence conditions, including the empty board. -/
theorem isSolution_iff_peer (board : Board b) (f : Completion b) :
    IsSolution board f ↔
      (∀ c s, board c = some s → f c = s) ∧ ∀ c d, Peer c d → f c ≠ f d := by
  constructor
  · rintro ⟨hclue, hrow, hcol, hblock⟩
    refine ⟨hclue, ?_⟩
    rintro ⟨r, c⟩ ⟨r', c'⟩ ⟨hne, hr | hc | hb⟩ heq
    · change r = r' at hr
      subst r'
      exact hne (Prod.ext rfl ((unique_fibers_iff _).mp (hrow r) heq))
    · change c = c' at hc
      subst c'
      exact hne (Prod.ext ((unique_fibers_iff _).mp (hcol c) heq) rfl)
    · let x : Cell b := (r,c)
      let y : Cell b := (r',c')
      have hoff : offsetOf x = offsetOf y := by
        apply (unique_fibers_iff _).mp (hblock (blockOf x))
        change f (blockCell (blockOf x) (offsetOf x)) = f (blockCell (blockOf x) (offsetOf y))
        rw [blockCell_blockOf_offsetOf, show blockOf x = blockOf y from hb,
          blockCell_blockOf_offsetOf]
        exact heq
      apply hne
      calc
        x = blockCell (blockOf x) (offsetOf x) := (blockCell_blockOf_offsetOf _).symm
        _ = blockCell (blockOf y) (offsetOf y) := by rw [hoff, show blockOf x = blockOf y from hb]
        _ = y := blockCell_blockOf_offsetOf _
  · rintro ⟨hclue, hpeer⟩
    refine ⟨hclue, fun r => (unique_fibers_iff _).mpr ?_,
      fun c => (unique_fibers_iff _).mpr ?_, fun block => (unique_fibers_iff _).mpr ?_⟩
    · intro c c' h
      by_contra hne
      exact hpeer (r,c) (r,c') ⟨fun e => hne (congrArg Prod.snd e), Or.inl rfl⟩ h
    · intro r r' h
      by_contra hne
      exact hpeer (r,c) (r',c) ⟨fun e => hne (congrArg Prod.fst e), Or.inr (Or.inl rfl)⟩ h
    · intro i j h
      by_contra hne
      exact hpeer (blockCell block i) (blockCell block j)
        ⟨fun e => hne (by simpa using congrArg offsetOf e), Or.inr (Or.inr (by simp))⟩ h

/-- Satisfying indices decode to a valid completion, and any listed completion
chooses suitable indices. Repeated entries in the input lists are harmless. -/
theorem indexFeasible_iff (board : Board b) (domain : Cell b → List (Symbol b))
    (hcompat : ∀ c s, s ∈ domain c → Compatible board (c, s)) :
    (∃ ix : (c : Cell b) → Fin (domain c).length,
      ∀ c d, ¬ indexConflict domain c (ix c) d (ix d)) ↔
      ∃ f : Completion b, IsSolution board f ∧ ∀ c, f c ∈ domain c := by
  constructor
  · rintro ⟨ix, hix⟩
    let f : Completion b := fun c => (domain c).get (ix c)
    have hm (c : Cell b) : f c ∈ domain c := List.get_mem ..
    refine ⟨f, (isSolution_iff_peer board f).mpr ⟨?_, ?_⟩, hm⟩
    · intro c s hs
      exact hcompat c _ (hm c) s hs
    · intro c d hp he
      exact hix c d ⟨hp, he⟩
  · rintro ⟨f, hf, hm⟩
    choose ix hix using fun c => List.mem_iff_get.mp (hm c)
    refine ⟨ix, ?_⟩
    rintro c d ⟨hp, he⟩
    exact ((isSolution_iff_peer board f).mp hf).2 c d hp ((hix c).symm.trans (he.trans (hix d)))

/-- One entry for every allowed placement at a cell. The iteration order is
the product of the two increasing `Fin b` ranges. -/
def candidateLists (C : Finset (Candidate b)) (c : Cell b) : List (Symbol b) :=
  (((List.finRange b).product (List.finRange b)).filter (fun s => (c, s) ∈ C))

@[simp] theorem mem_candidateLists (C : Finset (Candidate b)) (c : Cell b) (s : Symbol b) :
    s ∈ candidateLists C c ↔ (c,s) ∈ C := by
  rcases s with ⟨i, j⟩
  simp [candidateLists, List.mem_finRange]

theorem availableIndexFeasible_iff (board : Board b) (C : Finset (Candidate b))
    (hc : C ⊆ compatibleCandidates board) :
    (∃ ix : (c : Cell b) → Fin (candidateLists C c).length,
      ∀ c d, ¬ indexConflict (candidateLists C) c (ix c) d (ix d)) ↔
      ∃ f : Completion b, IsSolution board f ∧ ∀ c, (c, f c) ∈ C := by
  simpa only [mem_candidateLists] using indexFeasible_iff board (candidateLists C)
    (fun c s h => (mem_compatibleCandidates board _).mp (hc ((mem_candidateLists ..).mp h)))

/-- The aggregate input size to the digit selectors counts each available
placement once, including when an entire cell domain is empty. -/
theorem sum_candidateLists_length (C : Finset (Candidate b)) :
    ∑ c, (candidateLists C c).length = C.card := by
  have hn (c : Cell b) : (candidateLists C c).Nodup :=
    ((List.nodup_finRange b).product (List.nodup_finRange b)).filter _
  have hlen (c : Cell b) :
      (candidateLists C c).length = ∑ s : Symbol b, if (c,s) ∈ C then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup (hn c), Finset.sum_boole]
    congr 1
    ext s
    simp
  calc
    _ = ∑ c : Cell b, ∑ s : Symbol b, if (c,s) ∈ C then 1 else 0 :=
      Finset.sum_congr rfl fun c _ => hlen c
    _ = ∑ a : Candidate b, if a ∈ C then 1 else 0 :=
      (Fintype.sum_prod_type (fun p : Cell b × Symbol b => if p ∈ C then (1 : ℕ) else 0)).symm
    _ = C.card := by simp

end Sudoku.Frontier.Domains

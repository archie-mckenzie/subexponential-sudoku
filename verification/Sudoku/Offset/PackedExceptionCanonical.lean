import Sudoku.Offset.PackedExceptionEnumerate
import Sudoku.Offset.PackedExceptionWeight
import Sudoku.Offset.PackedExceptionJoin
import Sudoku.SetCoverReduction

/-! Penalizing nonparent placements before the final tie-break preserves a
closest common completion in the sparse leaves. The two pin sets are included
in the candidate pool before computing any weighted fingerprint. -/
namespace Sudoku.Frontier.PackedExceptionCanonical

open Finset CanonicalCover ThirdDigitJoin
variable {b : ℕ}

/-- Scan the native clue-compatible placements and enforce every pin at its
cell. Conflicting pins remove every placement at that cell. -/
def eligible (B : Board b) (R U : Finset (Candidate b)) : Finset (Candidate b) :=
  (InputIndices.candidates B).toFinset.filter fun a =>
    ∀ p ∈ R ∪ U, p.1 = a.1 → a.2 = p.2

theorem eligible_sub (B : Board b) (R U : Finset (Candidate b)) :
    eligible B R U ⊆ compatibleCandidates B := by
  intro a ha
  exact (mem_compatibleCandidates B a).mpr ((InputIndices.mem_candidates B a).mp
    (List.mem_toFinset.mp (mem_filter.mp ha).1))

theorem admissible (B : Board b) (R U : Finset (Candidate b)) (h : Completion b)
    (sol : IsSolution B h) :
    candidateSet h ⊆ eligible B R U ↔ Pins (R ∪ U) h := by
  constructor
  · intro sub p hp
    have hm := sub (show (p.1,h p.1) ∈ candidateSet h by simp)
    exact (mem_filter.mp hm).2 p hp rfl
  · intro pins a ha
    have he := (mem_candidateSet h a).mp ha
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr ((InputIndices.mem_candidates B a).mpr ?_),?_⟩
    · intro s hs
      exact he.symm.trans (sol.1 _ _ hs)
    · intro p hp heq
      exact he.symm.trans ((congrArg h heq.symm).trans (pins p hp))

private def layout (b : ℕ) : Coord b × Coord b ≃ Cell b where
  toFun p := blockCell p.1 p.2
  invFun c := (blockOf c,offsetOf c)
  left_inv := by intro p; simp
  right_inv := by intro c; simp

/-- The additive cover penalty equals the number of third-value cells summed
over the packed decoder's boxes. -/
theorem penalty_grid (f g h : Completion b) :
    PackedExceptionWeight.penalty f g (candidateSet h) = PackedExceptionJoin.cost f g h := by
  classical
  let term := fun c : Cell b => if h c ≠ f c ∧ h c ≠ g c then 1 else 0
  have ht : PackedExceptionWeight.penalty f g (candidateSet h) = ∑ c, term c := by
    unfold PackedExceptionWeight.penalty
    rw [card_filter,candidateSet,sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq)]
    simp [PackedExceptionWeight.outside,term]
  rw [ht,← (layout b).sum_comp term, Fintype.sum_prod_type]
  simp only [PackedExceptionJoin.cost,PackedExceptionJoin.bad,card_filter]
  rfl

-- Use the native decidable equality in the ordered container interface too.
private abbrev order (b : ℕ) : LinearOrder (Candidate b) := by
  let eqc : DecidableEq (Candidate b) := inferInstance
  let ord := LinearOrder.lift' (InputIndices.candidateEquiv b) (InputIndices.candidateEquiv b).injective
  exact {ord with
    toDecidableEq := eqc
    compare_eq_compareOfLessAndEq := fun a c => by
      have he : eqc = ord.toDecidableEq := Subsingleton.elim _ _
      rw [he]
      exact ord.compare_eq_compareOfLessAndEq a c}

local instance : LinearOrder (Candidate b) := order b

def d (b ell : ℕ) := ContainerEntropy.degree (4*b^4) ell

def domain (C : Finset (Candidate b)) (c : Cell b) : Finset (Symbol b) :=
  univ.filter fun s => (c,s) ∈ C

@[simp] theorem mem_domain (C : Finset (Candidate b)) (c : Cell b) (s : Symbol b) :
    s ∈ domain C c ↔ (c,s) ∈ C := by simp [domain]

theorem sum_domain (C : Finset (Candidate b)) : ∑ c, (domain C c).card = C.card := by
  calc
    _ = ∑ c : Cell b, ∑ s : Symbol b, if (c,s) ∈ C then 1 else 0 := by simp [domain]
    _ = ∑ a : Candidate b, if a ∈ C then 1 else 0 :=
      (Fintype.sum_prod_type (fun a : Candidate b => if a ∈ C then (1 : ℕ) else 0)).symm
    _ = C.card := by simp

noncomputable def containers (B : Board b) (R U : Finset (Candidate b))
    (f g : Completion b) (ell : ℕ) :=
  PackedExceptionEnumerate.containers (eligible B R U) candidateEdge
    (PackedExceptionWeight.weight f g) univ 4 ell (d b ell)

private theorem spec (B : Board b) (R U : Finset (Candidate b)) (f g : Completion b)
    (ell : ℕ) (pos : 0 < ell) (size : ell ≤ b^4) :
    (containers B R U f g ell).card < (d b ell)^ell ∧
    (∀ C ∈ containers B R U f g ell, C ⊆ eligible B R U ∧ C.card < 2*ell*d b ell) ∧
    ∀ S ∈ family (eligible B R U) candidateEdge (PackedExceptionWeight.weight f g),
      ∃ C ∈ containers B R U f g ell, S ⊆ C := by
  have budget := ContainerEntropy.four_uniform_budget (4*b^4) ell pos (Nat.mul_le_mul_left 4 size)
  exact PackedExceptionEnumerate.container_spec (eligible B R U) candidateEdge
    (PackedExceptionWeight.weight f g) (univ : Finset (Requirement b)) 4 ell (d b ell)
    (PackedExceptionWeight.separates f g _) pos (ContainerEntropy.degree_pos _ _)
    (fun _ _ => subset_univ _) (fun a _ => (candidateEdge_card a).le)
    (by simpa only [card_univ,card_requirement,d] using budget)

theorem bounds (B : Board b) (R U : Finset (Candidate b)) (f g : Completion b)
    (ell : ℕ) (pos : 0 < ell) (size : ell ≤ b^4) :
    (containers B R U f g ell).card < (d b ell)^ell ∧
    ∀ C ∈ containers B R U f g ell, C ⊆ eligible B R U ∧ C.card < 2*ell*d b ell :=
  let properties := spec B R U f g ell pos size
  ⟨properties.1, properties.2.1⟩

/-- Any joint solution can be replaced by one at least as close to the two
parents inside one of the actual weighted containers. In particular an
optimum joint witness survives for all sufficiently large fingerprint schedules. -/
theorem retain (B : Board b) (R U : Finset (Candidate b)) (f g h : Completion b)
    (joint : Joint B R U h) (ell : ℕ) (pos : 0 < ell) (size : ell ≤ b^4) :
    ∃ C ∈ containers B R U f g ell, ∃ h' : Completion b,
      Joint B R U h' ∧ candidateSet h' ⊆ C ∧
      PackedExceptionJoin.cost f g h' ≤ PackedExceptionJoin.cost f g h := by
  let A := eligible B R U
  let w := PackedExceptionWeight.weight f g
  have hs : candidateSet h ⊆ A := (admissible B R U h joint.1).mpr joint.2
  have orig := (candidateSet_isExactCover_iff B h).mpr joint.1
  obtain ⟨T,hT,hu,hcost⟩ := exists_canonical A candidateEdge w (candidateSet h) hs
  have card := PackedExceptionWeight.card_le f g hcost
  have small : SetCoverReduction.IsSmallCover B T := by
    refine ⟨hT.1.trans (eligible_sub B R U),?_,card.trans ?_⟩
    · intro q
      obtain ⟨p,hp,hq⟩ := ((SetCoverReduction.isExactCover_iff_smallCover B _).mp orig).2.1 q
      exact mem_biUnion.mp (show q ∈ covered candidateEdge T by
        rw [hu]; exact mem_biUnion.mpr ⟨p,hp,hq⟩)
    · rw [candidateSet_card,card_cell]
  have exactT := SetCoverReduction.isExactCover_of_smallCover B T small
  let h' := completionOfCover B T exactT
  have h'grid := completionOfCover_isSolution B T exactT
  have h'eq : candidateSet h' = T := candidateSet_completionOfCover B T exactT
  have heq : T.card = (candidateSet h).card := by rw [←h'eq,candidateSet_card,candidateSet_card]
  obtain ⟨C,hC,hsub⟩ := (spec B R U f g ell pos size).2.2 T ((mem_family ..).mpr hT)
  refine ⟨C,hC,h',⟨h'grid,(admissible B R U h' h'grid).mp (h'eq ▸ hT.1)⟩,h'eq ▸ hsub,?_⟩
  rw [←penalty_grid,←penalty_grid,h'eq]
  exact PackedExceptionWeight.penalty_le f g heq hcost

end Sudoku.Frontier.PackedExceptionCanonical

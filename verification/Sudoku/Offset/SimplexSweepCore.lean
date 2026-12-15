import Sudoku.Offset.PackedExceptionCanonical
import Sudoku.Offset.PackedExceptionSchedule
import Sudoku.Offset.SimplexSweepBranch

/-! A uniform raw Sudoku sparsifier, retaining full placement identities
and bounding the degree at every native requirement. -/
namespace Sudoku.Frontier.SimplexSweep

open Finset Filter Asymptotics ThirdDigitJoin
open PackedExceptionSchedule (ell degree enumeration)

variable {b : ℕ}

def size (b : ℕ) := 4 * b^4

def limit (b : ℕ) := (Nat.log 2 (size b + 16) + 1)^8
def normalFuel (b : ℕ) := size b / (Nat.log 2 (size b + 16) + 1)^2 + 1

/-- Only arithmetic tests. The small-size fallback never tests existence. -/
def scheduled (b : ℕ) : Prop :=
  4 * ell (size b) ≤ size b ∧
  2 * ell (size b) * degree (size b) ≤ limit b * normalFuel b

instance : Decidable (scheduled b) := by unfold scheduled; infer_instance

def depth (b : ℕ) := if scheduled b then normalFuel b else b^6

/-- Two identical arrays supply a fixed deterministic tie-break.
They need not be solutions or additional inputs. -/
def tie (b : ℕ) : Completion b := fun c => c.1

noncomputable def roots (B : Board b) (R U : Finset (Candidate b)) :
    Finset (Finset (Candidate b)) :=
  if scheduled b then
    PackedExceptionCanonical.containers B R U (tie b) (tie b) (ell (size b))
  else {PackedExceptionCanonical.eligible B R U}

noncomputable def leaves (B : Board b) (R U : Finset (Candidate b)) :
    Finset (Finset (Candidate b)) :=
  (roots B R U).biUnion fun A => SimplexSweepBranch.branches B A (limit b) (depth b)

def count (b : ℕ) : ℕ :=
  degree (size b)^ell (size b) * (b^6+1)^depth b

theorem ell_pos (n : ℕ) : 0 < ell n := Nat.succ_pos _

theorem ell_cap (h : scheduled b) : ell (size b) ≤ b^4 := by
  have hz : 4 * ell (size b) ≤ 4*b^4 := h.1
  omega

theorem degree_pos (n : ℕ) : 0 < degree n := ContainerEntropy.degree_pos _ _

variable {B : Board b} {R U A C : Finset (Candidate b)} {f : Completion b}

theorem root_card (B : Board b) (R U : Finset (Candidate b)) :
    (roots B R U).card ≤ degree (size b)^ell (size b) := by
  unfold roots
  split
  next h =>
    exact (PackedExceptionCanonical.bounds B R U _ _ _ (ell_pos _) (ell_cap h)).1.le
  next =>
    rw [card_singleton]
    exact Nat.one_le_pow _ _ (degree_pos _)

theorem root_size (h : A ∈ roots B R U) :
    A ⊆ PackedExceptionCanonical.eligible B R U ∧ A.card ≤ limit b * depth b := by
  unfold roots at h
  unfold depth
  split at h
  next good =>
    rw [ite_eq_left good]
    have hb := (PackedExceptionCanonical.bounds B R U (tie b) (tie b) _
      (ell_pos _) (ell_cap good)).2 A h
    exact ⟨hb.1, hb.2.le.trans good.2⟩
  next bad =>
    rw [ite_eq_right bad]
    have hl : 1 ≤ limit b := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine ⟨(mem_singleton.mp h).subset, ?_⟩
    exact (card_le_univ A).trans ((card_candidate b).le.trans
      (Nat.le_mul_of_pos_left _ hl))

theorem eligible (h : C ∈ leaves B R U) : C ⊆ PackedExceptionCanonical.eligible B R U := by
  obtain ⟨A,hA,hC⟩ := mem_biUnion.mp h
  exact (SimplexSweepBranch.subset hC).trans (root_size hA).1

theorem compatible (h : C ∈ leaves B R U) : C ⊆ compatibleCandidates B :=
  (eligible h).trans (PackedExceptionCanonical.eligible_sub ..)

theorem screen (h : C ∈ leaves B R U) {a : Candidate b} (ha : a ∈ C) :
    InputIndices.allowed B a = true ∧ ∀ p ∈ R ∪ U, p.1 = a.1 → p = a := by
  refine ⟨(InputIndices.allowed_eq_true ..).mpr ((mem_compatibleCandidates ..).mp
    (compatible h ha)), ?_⟩
  exact fun p hp same => Prod.ext same ((mem_filter.mp (eligible h ha)).2 p hp same).symm

theorem degree_le (h : C ∈ leaves B R U) (r : Requirement b) :
    (C.filter fun a => r ∈ candidateEdge a).card ≤
      (Nat.log 2 (4*b^4+16)+1)^8 := by
  obtain ⟨A,hA,hC⟩ := mem_biUnion.mp h
  exact SimplexSweepBranch.degree_le (root_size hA).2 hC r

theorem card_le (B : Board b) (R U : Finset (Candidate b)) :
    (leaves B R U).card ≤ count b := by
  unfold leaves count
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _A ∈ roots B R U, (b^6+1)^depth b :=
      sum_le_sum fun A _ => SimplexSweepBranch.card_le B A _ _
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (root_card ..)

theorem roots_complete (sol : Joint B R U f) :
    ∃ A ∈ roots B R U, ∃ g : Completion b, Joint B R U g ∧ candidateSet g ⊆ A := by
  unfold roots
  split
  next good =>
    obtain ⟨A,hA,g,hg,sub,_⟩ := PackedExceptionCanonical.retain B R U (tie b) (tie b) f
      sol _ (ell_pos _) (ell_cap good)
    exact ⟨A,hA,g,hg,sub⟩
  next =>
    exact ⟨_, mem_singleton_self _,f,sol,
      (PackedExceptionCanonical.admissible B R U f sol.1).mpr sol.2⟩

theorem complete (sol : Joint B R U f) :
    ∃ C ∈ leaves B R U, ∃ g : Completion b, Joint B R U g ∧ candidateSet g ⊆ C := by
  obtain ⟨A,hA,g,hg,sub⟩ := roots_complete sol
  obtain ⟨C,hC,inside⟩ := SimplexSweepBranch.preserve_any (limit b) (depth b) hg.1 sub
  exact ⟨C,mem_biUnion.mpr ⟨A,hA,hC⟩,g,hg,inside⟩

theorem sound (h : C ∈ leaves B R U) (sol : IsSolution B f) (sub : candidateSet f ⊆ C) :
    Joint B R U f :=
  ⟨sol,(PackedExceptionCanonical.admissible B R U f sol).mp (sub.trans (eligible h))⟩

theorem iff_solvable (B : Board b) (R U : Finset (Candidate b)) :
    (∃ f, Joint B R U f) ↔
      ∃ C ∈ leaves B R U, ∃ f : Completion b, IsSolution B f ∧ candidateSet f ⊆ C := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨C,hC,g,hg,sub⟩ := complete hf
    exact ⟨C,hC,g,hg.1,sub⟩
  · rintro ⟨C,hC,f,sol,sub⟩
    exact ⟨f,sound hC sol sub⟩

end Sudoku.Frontier.SimplexSweep

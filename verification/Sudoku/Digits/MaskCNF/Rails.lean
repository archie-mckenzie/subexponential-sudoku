import Sudoku.SequentialOneCNF
import Sudoku.Digits.MaskCNF.Code

/-! Numeric membership for the endpoint and transition clauses of one digit rail. -/

namespace Sudoku.Frontier.DigitWireMembershipRails

open OAI.Algorithms.SubexponentialSAT

/-- The four clauses emitted at one transition. The argument order is the input,
current state, next state, then the transition kind. -/
def stepCodes (x p q : ℕ) : ℕ → List ℕ
  | 0 => [2*p, 2*q+1]
  | 1 => [2*x, 2*q+1]
  | 2 => [2*p+1, 2*x+1, 2*q]
  | _ => [2*p, 2*x]

/-- Tags zero and one encode the endpoints. Each subsequent group of four
encodes one transition in input order. -/
def codes (r : ℕ) (sel state : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [2 * state 0]
  | 1 => [2 * state r + 1]
  | a+2 => stepCodes (sel (a/4)) (state (a/4)) (state (a/4+1)) (a%4)

private theorem transition_mem {V : Type*} [DecidableEq V] (number : V → ℕ)
    (x p q : V) (S : Finset ℕ) :
    S ∈ (SequentialOneCNF.transition x p q).image (codeSet number) ↔
      ∃ j : Fin 4, (stepCodes (number x) (number p) (number q) j).toFinset = S := by
  simp only [SequentialOneCNF.transition, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [stepCodes, codeSet, code]⟩
    · exact ⟨1, by simp [stepCodes, codeSet, code]⟩
    · exact ⟨2, by simp [stepCodes, codeSet, code]⟩
    · exact ⟨3, by simp [stepCodes, codeSet, code]⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [stepCodes, codeSet, code]

/-- A code set belongs to a renamed rail exactly when it equals the code
set of one of its bounded natural tags. The numbering can be chosen freely. -/
theorem mem_iff {V : Type*} [DecidableEq V] {r : ℕ} (number : V → ℕ)
    (input : Fin r → V) (counter : Fin (r+1) → V) (sel state : ℕ → ℕ)
    (hs : ∀ i : Fin r, number (input i) = sel i)
    (hp : ∀ i : Fin (r+1), number (counter i) = state i) (S : Finset ℕ) :
    S ∈ (SequentialOneCNF.formula input counter).image (codeSet number) ↔
      ∃ tag < 2 + 4*r, (codes r sel state tag).toFinset = S := by
  simp only [SequentialOneCNF.formula, Finset.image_union, Finset.image_insert,
    Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.biUnion_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    transition_mem, hs, hp, Fin.val_castSucc, Fin.val_succ]
  have h0 : codeSet number {⟨counter 0,false⟩} = (codes r sel state 0).toFinset := by
    simp [codeSet, code, hp, codes]
  have h1 : codeSet number {⟨counter (Fin.last r),true⟩} = (codes r sel state 1).toFinset := by
    simp [codeSet, code, hp, codes]
  rw [h0, h1]
  constructor
  · rintro ((rfl | rfl) | ⟨i,j,h⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · refine ⟨4*i.val + j.val + 2, by have := i.isLt; have := j.isLt; omega, ?_⟩
      change (stepCodes (sel ((4*i.val+j.val)/4)) (state ((4*i.val+j.val)/4))
        (state ((4*i.val+j.val)/4+1)) ((4*i.val+j.val)%4)).toFinset = S
      have hj := j.isLt
      simpa only [show (4*i.val+j.val)/4 = i.val by omega,
        show (4*i.val+j.val)%4 = j.val by omega] using h
  · rintro ⟨tag,ht,h⟩
    rcases tag with _ | _ | a
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inr ⟨⟨a/4, by omega⟩, ⟨a%4, by omega⟩, h⟩

/-- Every literal emitted at a valid tag fits in the fixed literal universe. -/
theorem codes_lt {r bound : ℕ} {sel state : ℕ → ℕ}
    (hs : ∀ i < r, sel i < bound) (hp : ∀ i ≤ r, state i < bound)
    {tag : ℕ} (ht : tag < 2+4*r) {j : ℕ} (hj : j ∈ codes r sel state tag) :
    j < 2*bound := by
  rcases tag with _ | _ | a
  · simp [codes] at hj
    have := hp 0 (Nat.zero_le _)
    omega
  · simp [codes] at hj
    have := hp r le_rfl
    omega
  · have hi : a/4 < r := by omega
    have hx := hs _ hi
    have hprev := hp _ hi.le
    have hnext : state (a/4+1) < bound := hp (a/4+1) hi
    dsimp only [codes] at hj
    generalize he : a%4 = z at hj
    have hz : z < 4 := by omega
    interval_cases z <;> simp [stepCodes] at hj <;> omega

end Sudoku.Frontier.DigitWireMembershipRails

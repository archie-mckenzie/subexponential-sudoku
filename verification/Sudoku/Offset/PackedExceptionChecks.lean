import Sudoku.CoverSearch
import Sudoku.Encoding
import Sudoku.SudokuInputIndices
import Sudoku.Offset.ThirdDigitJoin

/-! Recover a completion by deleting candidates while preserving feasibility.
The oracle may impose additional conditions on the witness. -/

namespace Sudoku.Frontier.RBCommonAlgorithm

open InputIndices
variable {b : ℕ}

/-- Look up each cell's surviving digit in the final mask. -/
def decode (S : Finset (Candidate b)) (c : Cell b) : Symbol b :=
  (((List.finRange (b^2)).map (coordEquiv b).symm).find? fun d => decide ((c,d) ∈ S)).getD c.1

end Sudoku.Frontier.RBCommonAlgorithm

namespace Sudoku.Frontier.PackedExceptionChecks

open Finset InputIndices RBCommonAlgorithm
variable {b : ℕ}

private theorem decode_eq {S : Finset (Candidate b)} {g : Completion b}
    (hs : S = candidateSet g) : decode S = g := by
  subst S
  funext c
  let digits := (List.finRange (b^2)).map (coordEquiv b).symm
  have hmem : g c ∈ digits := List.mem_map.mpr ⟨coordEquiv b _,List.mem_finRange _,Equiv.symm_apply_apply ..⟩
  change (digits.find? _).getD c.1 = g c
  cases h : digits.find? (fun d => decide ((c,d) ∈ candidateSet g)) with
  | none => exact False.elim ((List.find?_eq_none.mp h) _ hmem (by simp))
  | some d =>
    have he := List.find?_some h
    simpa [eq_comm] using he

/-- Try every candidate deletion on acceptance, then decode the minimal mask. -/
def solve (ask : Finset (Candidate b) → Bool) : Option (Completion b) × ℕ :=
  if ask univ then
    let (T,n) := CoverSearch.run ask (InputIndices.allCandidates b) univ
    (some (RBCommonAlgorithm.decode T),1+n)
  else (none,1)

/-- The deletion search preserves the witness property and uses at most
one initial query plus one query per candidate. -/
theorem solve_for (OK : Completion b → Prop) (ask : Finset (Candidate b) → Bool)
    (correct : ∀ M, ask M = true ↔ ∃ h, OK h ∧ candidateSet h ⊆ M) :
    (∀ h, (solve ask).1 = some h → OK h) ∧
    ((solve ask).1.isSome = true ↔ ∃ h, OK h) ∧
    (solve ask).2 ≤ 1+b^6 := by
  have start : ask univ = true ↔ ∃ h, OK h := by simpa using correct univ
  by_cases hy : ask univ = true
  · let Covers := fun S => ∃ h, S = candidateSet h ∧ OK h
    have represent (M) : ask M = true ↔
        ∃ S ⊆ M, S.card ≤ Fintype.card (Cell b) ∧ Covers S := by
      rw [correct]
      constructor
      · rintro ⟨h,good,mask⟩
        exact ⟨_,mask,(candidateSet_card h).le,h,rfl,good⟩
      · rintro ⟨_,mask,_,h,rfl,good⟩
        exact ⟨h,good,mask⟩
    obtain ⟨_,_,⟨h,he,good⟩,calls⟩ := CoverSearch.run_returns_cover ask _ Covers represent
      (InputIndices.allCandidates b) univ (fun a _ =>
        List.mem_map.mpr ⟨InputIndices.candidateEquiv b a,by simp,by simp⟩) hy
    have grid := decode_eq he
    simp only [solve,hy,↓reduceIte,grid,Option.some.injEq,Option.isSome_some,calls,
      InputIndices.allCandidates_length,le_refl,and_true]
    exact ⟨fun _ ht => ht ▸ good,fun _ => ⟨_,good⟩,fun _ => trivial⟩
  · have hn := Bool.eq_false_iff.mpr hy
    have no : ¬∃ h, OK h := fun hh => hy (start.mpr hh)
    simpa [solve,hn] using no

end Sudoku.Frontier.PackedExceptionChecks

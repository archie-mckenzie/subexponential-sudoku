import Sudoku.Digits.Bounds.LeafRateDigitRecords
import Sudoku.NativeSudokuDecision

/-! Digit formulas for arbitrary global recovery masks. All Sudoku rules are
present in each leaf. The input mask alone controls which placements are
permitted, so this interface serves all queries to the recovery program. -/

namespace Sudoku.Frontier.DigitMask

open OAI.Algorithms.SubexponentialSAT
open LeafRateDigitCore LeafRateDigitRecords
open SudokuContainerFormulas

/-- A clue-free reference board permits every placement index. -/
def blank (b : ℕ) : Board b := fun _ => none

theorem all_available (b : ℕ) (C : Finset (Fin (b^6))) :
    C ⊆ InputIndices.initialAvailable (blank b) := by
  intro i _
  rw [InputIndices.mem_initialAvailable]
  simp [Compatible, blank]

theorem leaf_subset (b : ℕ) (C : Finset (Fin (b^6))) :
    LeafRateDigitDecode.leaf C ⊆ SetCoverReduction.setFamily (blank b) :=
  LeafRateDigitDecode.subset_setFamily _ C (all_available b C)

theorem record_cover_iff (k : ℕ) (hk : 0 < k) (b : ℕ) (w : List Bool) :
    SAT.Satisfiable (formulaOfRecord b k w) ↔ BoundedCover b (indices b w) :=
  LeafRateDigitDecode.satisfiable_iff_cover k hk (blank b) _ (all_available b _)

/-- Physical large-branch semantics with its native small-input fallback. -/
noncomputable def family (b ell : ℕ) (mask : List Bool) : Finset (Finset (Fin (b^6))) :=
  if 4*ell ≤ 4*b^4 then
    containerFamily ell (ContainerEntropy.degree (4*b^4) ell) (InputIndices.indexedEdge b) mask
  else {FinMaskSelection.decode (b^6) mask}

theorem boundedCover_iff (b ell : ℕ) (hell : 0 < ell) (mask : List Bool) :
    BoundedCover b (FinMaskSelection.decode (b^6) mask) ↔
      ∃ C ∈ family b ell mask, BoundedCover b C := by
  unfold family
  split
  · rename_i hsize
    have h := feasible_iff ell hell hsize (InputIndices.indexedEdge b) mask (fun i => by simp)
      Finset.univ (b^4)
    simpa only [IndexedContainerCorrectness.feasible_univ_iff, BoundedCover] using h
  · simp

/-- The membership predicate can come from any exact native CNF serializer.
Only the physical records actually present need a correctness proof. -/
theorem disjunction_iff (b ell : ℕ) (hell : 0 < ell) (mask : List Bool) (ws : List (List Bool))
    (hfamily : decoded b ws = family b ell mask) (accepts : List Bool → Prop)
    (hac : ∀ w ∈ ws, accepts w ↔ BoundedCover b (indices b w)) :
    (∃ w ∈ ws, accepts w) ↔ NativeSudokuDecision.answer b mask = true := by
  rw [NativeSudokuDecision.answer_eq_true, boundedCover_iff b ell hell mask, ← hfamily]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨_, (mem_decoded b ws _).mpr ⟨w, hw, rfl⟩, (hac w hw).mp hs⟩
  · rintro ⟨C, hC, hc⟩
    obtain ⟨w, hw, rfl⟩ := (mem_decoded b ws C).mp hC
    exact ⟨w, hw, (hac w hw).mpr hc⟩

theorem result_iff (k : ℕ) (hk : 0 < k) (b ell : ℕ) (hell : 0 < ell)
    (mask : List Bool) (ws : List (List Bool))
    (hfamily : decoded b ws = family b ell mask) :
    (∃ w ∈ ws, SAT.Satisfiable (formulaOfRecord b k w)) ↔
      NativeSudokuDecision.answer b mask = true :=
  disjunction_iff b ell hell mask ws hfamily _ (fun w _ => record_cover_iff k hk b w)

theorem fallback_family (b ell : ℕ) (mask : List Bool) (hsmall : ¬ 4*ell ≤ 4*b^4) :
    decoded b [mask.reverse] = family b ell mask := by
  simp [family, hsmall, decoded]

theorem record_bounds (b ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ 4*b^4)
    (mask : List Bool) (ws : List (List Bool)) (hfamily : decoded b ws = family b ell mask)
    (w : List Bool) (hw : w ∈ ws) :
    indices b w ⊆ FinMaskSelection.decode (b^6) mask ∧
    (indices b w).card < 2*ell*ContainerEntropy.degree (4*b^4) ell := by
  have hmem := (mem_decoded b ws (indices b w)).mpr ⟨w,hw,rfl⟩
  rw [hfamily, family, ite_eq_left hsize] at hmem
  exact member_bounds ell hell hsize (InputIndices.indexedEdge b) mask (fun i => by simp) _ hmem

theorem leaf_card_lt (b ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ 4*b^4)
    (mask : List Bool) (ws : List (List Bool)) (hf : decoded b ws = family b ell mask)
    (w : List Bool) (hw : w ∈ ws) :
    (leafOfRecord b w).card < 2*ell*ContainerEntropy.degree (4*b^4) ell := by
  rw [leafOfRecord, LeafRateDigitDecode.card_leaf]
  exact (record_bounds b ell hell hsize mask ws hf w hw).2

theorem large_records {b ell : ℕ} (hsize : 4*ell ≤ 4*b^4) (mask : List Bool)
    {a c : OuterPreprocessingPorts.Data}
    (hr : Result (InputIndices.indexedEdge b) mask ell (ContainerEntropy.degree (4*b^4) ell) a c) :
    ∃ ws : List (List Bool), c.stacks OuterPreprocessingPorts.Port.output =
      ProgramEncoding.encodeRecords ws ∧
      ws.length ≤ SubsetTargetProgram.targetCount (4*b^4) (4*ell) ∧
      (∀ w ∈ ws, w.length = b^6) ∧ decoded b ws = family b ell mask := by
  simpa only [decoded, family, ite_eq_left hsize] using hr.records

end Sudoku.Frontier.DigitMask

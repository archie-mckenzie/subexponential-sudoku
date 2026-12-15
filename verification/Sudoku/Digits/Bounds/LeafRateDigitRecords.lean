import Sudoku.Digits.Bounds.LeafRateDigitCore
import Sudoku.Digits.Bounds.LeafRateDigitDecode
import Sudoku.RecoveryProgramSudoku
import Sudoku.OuterFallbackProgram

/-! Correctness of the digit formulas for the actual global-index container
records. Each word is decoded in the physical stack orientation. The argument
uses the canonical weights attached to global indices throughout. -/
namespace Sudoku.Frontier.LeafRateDigitRecords

open OAI.Algorithms.SubexponentialSAT
open LeafRateDigitCore OuterPreprocessingPorts
open scoped BigOperators
variable {m N b : ℕ}

theorem family_eq_four (ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ N)
    (edge : Fin m → Finset (Fin N)) (mask : Word) (hw : ∀ i, (edge i).card ≤ 4) :
    containerFamily ell (ContainerEntropy.degree N ell) edge mask =
      ExplicitWeightSparsification.fourContainers (FinMaskSelection.decode m mask)
        edge CanonicalWeights.weight (Finset.univ : Finset (Fin N)) ell := by
  have hs := CanonicalCover.small_family_card_le_binomial
    (FinMaskSelection.decode m mask) edge CanonicalWeights.weight
    (ExplicitWeightSparsification.indexed_separates (FinMaskSelection.decode m mask))
    (Finset.univ : Finset (Fin N)) 4 ell (fun _ _ => Finset.subset_univ _) (fun i _ => hw i)
  have hb : (smallFamily ell edge mask).card ≤ ∑ j ∈ Finset.range (4*ell+1), N.choose j := by
    simpa only [smallFamily, OuterLargeBranch.canonicalFamily, OuterLargeBranch.ground,
      GreedyContainers.small, Finset.card_univ, Fintype.card_fin] using hs
  rw [containerFamily_eq_full ell _ edge mask hell (ContainerEntropy.degree_pos _ _)
    (hb.trans_lt (ContainerEntropy.four_uniform_budget N ell hell hsize))]
  symm
  simpa only [ExplicitWeightSparsification.containers, OuterLargeBranch.ground,
    OuterLargeBranch.canonicalFamily, Finset.card_univ, Fintype.card_fin] using
    ExplicitWeightSparsification.fourContainers_eq (FinMaskSelection.decode m mask) edge
      CanonicalWeights.weight (ExplicitWeightSparsification.indexed_separates _)
      (Finset.univ : Finset (Fin N)) ell hell (by simpa using hsize)
      (fun _ _ => Finset.subset_univ _) (fun i _ => hw i)

theorem member_bounds (ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ N)
    (edge : Fin m → Finset (Fin N)) (mask : Word) (hw : ∀ i, (edge i).card ≤ 4)
    (C : Finset (Fin m))
    (hC : C ∈ containerFamily ell (ContainerEntropy.degree N ell) edge mask) :
    C ⊆ FinMaskSelection.decode m mask ∧ C.card < 2*ell*ContainerEntropy.degree N ell := by
  rw [family_eq_four ell hell hsize edge mask hw] at hC
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (ExplicitWeightSparsification.four_container_bounds (FinMaskSelection.decode m mask) edge
      CanonicalWeights.weight (ExplicitWeightSparsification.indexed_separates _)
      (Finset.univ : Finset (Fin N)) ell hell (by simpa using hsize)
      (fun _ _ => Finset.subset_univ _) (fun i _ => hw i)).2.1 C hC

theorem feasible_iff (ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ N)
    (edge : Fin m → Finset (Fin N)) (mask : Word) (hw : ∀ i, (edge i).card ≤ 4)
    (target : Finset (Fin N)) (budget : ℕ) :
    SetCoverSparsification.Feasible (FinMaskSelection.decode m mask) edge target budget ↔
      ∃ C ∈ containerFamily ell (ContainerEntropy.degree N ell) edge mask,
        SetCoverSparsification.Feasible C edge target budget := by
  rw [family_eq_four ell hell hsize edge mask hw]
  exact ExplicitWeightSparsification.indexed_four_decision_preserved _ _ _ _ hell
    (by simpa using hsize) (fun _ _ => Finset.subset_univ _) (fun i _ => hw i) target budget

abbrev indices (b : ℕ) (word : Word) := FinMaskSelection.decode (b^6) word.reverse
abbrev leafOfRecord (b : ℕ) (word : Word) := LeafRateDigitDecode.leaf (indices b word)
noncomputable abbrev formulaOfRecord (b k : ℕ) (word : Word) :=
  LeafRateDigitsSudoku.formula k (leafOfRecord b word)

theorem decode_compatibility (board : Board b) :
    FinMaskSelection.decode (b^6) (InputIndices.compatibilityMask board) =
      InputIndices.initialAvailable board := by
  ext i
  exact FinMaskSelection.mem_decode.trans (RecoveryProgramSudoku.initial_position board i)

private theorem solution_iff_cover (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      SudokuContainerFormulas.BoundedCover b (InputIndices.initialAvailable board) := by
  rw [InputIndices.hasSolution_iff_indexedSmallCover board]
  constructor
  · rintro ⟨s, hs, hcover, hcard⟩
    exact ⟨s, hs, hcard, hcover⟩
  · rintro ⟨s, hs, hcard, hcover⟩
    exact ⟨s, hs, hcover, hcard⟩

/-- The physical fallback record is the original membership mask in the
stack orientation. It gives a correct digit formula even on the empty board. -/
theorem fallback_spec (k : ℕ) (hk : 0 < k) (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      SAT.Satisfiable (formulaOfRecord b k (InputIndices.compatibilityMask board).reverse) := by
  have h : indices b (InputIndices.compatibilityMask board).reverse =
      InputIndices.initialAvailable board := by
    simpa only [indices, List.reverse_reverse] using decode_compatibility board
  rw [solution_iff_cover]
  change _ ↔ SAT.Satisfiable (LeafRateDigitsSudoku.formula k
    (LeafRateDigitDecode.leaf (indices b (InputIndices.compatibilityMask board).reverse)))
  rw [h]
  exact (LeafRateDigitDecode.satisfiable_iff_cover k hk board _ (Finset.Subset.refl _)).symm

/-- Executing the single-container fallback produces the one-record
input above in exactly the measured number of source transitions. -/
theorem fallback_runs (k : ℕ) (hk : 0 < k) (board : Board b) (a : Data)
    (ha : a.stacks Port.retained = InputIndices.compatibilityMask board)
    (ht : a.stacks Port.temporary = []) (hs : a.stacks Port.parseScratch = [])
    (ho : a.stacks Port.output = []) :
    StructuredCalls.Eval OuterFallbackProgram.command (12*b^6+14) a
      (OuterFallbackProgram.final a) ∧
    (OuterFallbackProgram.final a).stacks Port.output =
      ProgramEncoding.encodeRecords [(InputIndices.compatibilityMask board).reverse] ∧
    ((∃ f : Completion b, IsSolution board f) ↔
      SAT.Satisfiable (formulaOfRecord b k (InputIndices.compatibilityMask board).reverse)) := by
  refine ⟨?_, ?_, fallback_spec k hk board⟩
  · simpa only [ha, InputIndices.compatibilityMask_length] using
      OuterFallbackProgram.command_eval a ht hs ho
  · rw [OuterFallbackProgram.final_stacks a hs ho, Function.update_self, ha]

/-- The very words on the output port decide the original board through their
digit formulas. The numeric size bound applies separately to each output word,
even when two words describe the same container. -/
theorem emitted_spec (k : ℕ) (hk : 0 < k) (board : Board b)
    (ell : ℕ) (hell : 0 < ell) (hsize : 4*ell ≤ 4*b^4) (a final : Data)
    (hr : Result (InputIndices.indexedEdge b) (InputIndices.compatibilityMask board)
      ell (ContainerEntropy.degree (4*b^4) ell) a final) :
    ∃ words : List Word, final.stacks Port.output = ProgramEncoding.encodeRecords words ∧
      words.length ≤ SubsetTargetProgram.targetCount (4*b^4) (4*ell) ∧
      (∀ w ∈ words, w.length = b^6 ∧
        leafOfRecord b w ⊆ SetCoverReduction.setFamily board ∧
        (leafOfRecord b w).card < 2*ell*ContainerEntropy.degree (4*b^4) ell) ∧
      ((∃ f : Completion b, IsSolution board f) ↔
        ∃ w ∈ words, SAT.Satisfiable (formulaOfRecord b k w)) := by
  obtain ⟨words, hout, hcount, hlen, hfamily⟩ := hr.records
  let family := containerFamily ell (ContainerEntropy.degree (4*b^4) ell)
    (InputIndices.indexedEdge b) (InputIndices.compatibilityMask board)
  have member (C : Finset (Fin (b^6))) :
      C ∈ family ↔ ∃ w ∈ words, indices b w = C := by
    change C ∈ containerFamily _ _ _ _ ↔ _
    rw [← hfamily]
    simp only [List.mem_toFinset,List.mem_map,indices]
  have bounds (w : Word) (hw : w ∈ words) :
      indices b w ⊆ InputIndices.initialAvailable board ∧
      (indices b w).card < 2*ell*ContainerEntropy.degree (4*b^4) ell := by
    have h := member_bounds ell hell hsize (InputIndices.indexedEdge b)
      (InputIndices.compatibilityMask board) (fun i => by simp)
      _ ((member _).mpr ⟨w,hw,rfl⟩)
    rwa [decode_compatibility] at h
  refine ⟨words, hout, hcount, ?_, ?_⟩
  · intro w hw
    exact ⟨hlen w hw, LeafRateDigitDecode.subset_setFamily board _ (bounds w hw).1,
      (LeafRateDigitDecode.card_leaf_le _).trans_lt (bounds w hw).2⟩
  · have hcover := feasible_iff ell hell hsize (InputIndices.indexedEdge b)
      (InputIndices.compatibilityMask board) (fun i => by simp) Finset.univ (b^4)
    rw [decode_compatibility] at hcover
    simp only [IndexedContainerCorrectness.feasible_univ_iff] at hcover
    change SudokuContainerFormulas.BoundedCover b (InputIndices.initialAvailable board) ↔
      ∃ C ∈ family, SudokuContainerFormulas.BoundedCover b C at hcover
    rw [solution_iff_cover, hcover]
    constructor
    · rintro ⟨C,hC,hcov⟩
      obtain ⟨w,hw,rfl⟩ := (member C).mp hC
      exact ⟨w,hw,(LeafRateDigitDecode.satisfiable_iff_cover k hk board _ (bounds w hw).1).mpr hcov⟩
    · rintro ⟨w,hw,hsat⟩
      exact ⟨_,(member _).mpr ⟨w,hw,rfl⟩,
        (LeafRateDigitDecode.satisfiable_iff_cover k hk board _ (bounds w hw).1).mp hsat⟩

end Sudoku.Frontier.LeafRateDigitRecords

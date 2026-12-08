import Sudoku.ExplicitSudokuAllMasks
import Sudoku.SATFamilyShape
import Sudoku.IndexedContainerCorrectness

/-!
The SAT formulas corresponding to the physical container records emitted by
the native preprocessing program. Both record order reversals agree exactly
with the native batch serializer. Repeated records remain repeated formulas;
only the semantic cover predicate uses a finite set of decoded containers.
-/

namespace Sudoku.SudokuContainerFormulas

open OAI.Algorithms.SubexponentialSAT
open Filter
open ExplicitSudokuAllMasks

abbrev Formula := SATFormulaBatchExecution.Formula

/-- The physical batch order, including repeated container records. -/
def forms (b : ℕ) (words : List (List Bool)) : List Formula :=
  words.reverse.map (fun bits : List Bool =>
    (⟨variableCount b bits.reverse, formula b bits.reverse⟩ : Formula))

/-- Decoding a physical record reverses its stack-oriented mask bits. -/
def decoded (b : ℕ) (words : List (List Bool)) : Finset (Finset (Fin (b ^ 6))) :=
  (words.map (fun bits => FinMaskSelection.decode (b ^ 6) bits.reverse)).toFinset

def BoundedCover (b : ℕ) (available : Finset (Fin (b ^ 6))) : Prop :=
  ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
    ∀ u : Fin (4 * b ^ 4), ∃ i ∈ chosen, u ∈ InputIndices.indexedEdge b i

@[simp] theorem forms_length (b : ℕ) (words : List (List Bool)) :
    (forms b words).length = words.length := by simp [forms]

theorem mem_forms (b : ℕ) (words : List (List Bool)) (F : Formula) :
    F ∈ forms b words ↔ ∃ bits ∈ words,
      (⟨variableCount b bits.reverse, formula b bits.reverse⟩ : Formula) = F := by
  simp [forms]

theorem mem_decoded (b : ℕ) (words : List (List Bool))
    (container : Finset (Fin (b ^ 6))) :
    container ∈ decoded b words ↔
      ∃ bits ∈ words, FinMaskSelection.decode (b ^ 6) bits.reverse = container := by
  simp [decoded]

/-- Exact word equality for the native serializer; no reindexing or
equisatisfiability substitution occurs at the SAT input boundary. -/
theorem encoded_words_eq (b : ℕ) (words : List (List Bool))
    (hlen : ∀ bits ∈ words, bits.length = b ^ 6) :
    (forms b words).map (fun F => Encoding.encodeCNF F.2) =
      ContainerCNFBatchProgram.batchWords (4 * b ^ 4) (InputIndices.allRecords b) words := by
  unfold forms ContainerCNFBatchProgram.batchWords
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro bits hbits
  have hm : bits.reverse.length = b ^ 6 := by
    simpa only [List.length_reverse] using hlen bits (List.mem_reverse.mp hbits)
  exact (leafWord_eq_encode b bits.reverse hm).symm

theorem input_eq_batchWire (b : ℕ) (words : List (List Bool))
    (hlen : ∀ bits ∈ words, bits.length = b ^ 6) :
    SATFormulaBatchExecution.input (forms b words) =
      ContainerCNFBatchProgram.batchWire (4 * b ^ 4) (InputIndices.allRecords b) words := by
  unfold SATFormulaBatchExecution.input SATBatchController.wireWords
    ContainerCNFBatchProgram.batchWire
  rw [encoded_words_eq b words hlen]

theorem forms_width (b : ℕ) (words : List (List Bool))
    (F : Formula) (hF : F ∈ forms b words) : SAT.WidthAtMost 3 F.2 := by
  obtain ⟨bits, _, rfl⟩ := (mem_forms b words F).mp hF
  exact formula_width b bits.reverse

theorem forms_density (b : ℕ) (words : List (List Bool))
    (F : Formula) (hF : F ∈ forms b words) : F.2.card ≤ 4 * F.1 := by
  obtain ⟨bits, _, rfl⟩ := (mem_forms b words F).mp hF
  exact formula_card_le_four_variables b bits.reverse

/-- The variable count uses the selected original columns and exactly the
native prefix-counter auxiliaries. -/
theorem variables_eq_card (b : ℕ) (bits : List Bool) (hlen : bits.length = b ^ 6) :
    variableCount b bits.reverse =
      5 * (FinMaskSelection.decode (b ^ 6) bits.reverse).card + 4 * b ^ 4 := by
  have hm : bits.reverse.length = b ^ 6 := by simpa using hlen
  rw [variableCount_eq b bits.reverse hm]
  rw [← selected_card b bits.reverse hm]
  rfl

theorem forms_variables (b : ℕ) (words : List (List Bool))
    (hlen : ∀ bits ∈ words, bits.length = b ^ 6)
    (F : Formula) (hF : F ∈ forms b words) :
    4 * b ^ 4 ≤ F.1 ∧ F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 := by
  obtain ⟨bits, hbits, rfl⟩ := (mem_forms b words F).mp hF
  have hm : bits.reverse.length = b ^ 6 := by simpa using hlen bits hbits
  have hc : bits.reverse.count true ≤ b ^ 6 := by
    simpa only [hm] using (List.count_le_length (a := true) (l := bits.reverse))
  change 4 * b ^ 4 ≤ variableCount b bits.reverse ∧
    variableCount b bits.reverse ≤ 5 * b ^ 6 + 4 * b ^ 4
  rw [variableCount_eq b bits.reverse hm]
  omega

/-- Finite-set semantics discards multiplicity, while `forms_length` retains
every physical record for the execution and runtime theorems. -/
theorem exists_satisfiable_iff (b : ℕ) (words : List (List Bool)) :
    (∃ F ∈ forms b words, SAT.Satisfiable F.2) ↔
      ∃ container ∈ decoded b words, BoundedCover b container := by
  constructor
  · rintro ⟨F, hF, hsat⟩
    obtain ⟨bits, hbits, rfl⟩ := (mem_forms b words F).mp hF
    refine ⟨FinMaskSelection.decode (b ^ 6) bits.reverse,
      (mem_decoded b words _).mpr ⟨bits, hbits, rfl⟩, ?_⟩
    exact (formula_satisfiable_iff b bits.reverse).mp hsat
  · rintro ⟨container, hcontainer, hcover⟩
    obtain ⟨bits, hbits, rfl⟩ := (mem_decoded b words container).mp hcontainer
    refine ⟨⟨variableCount b bits.reverse, formula b bits.reverse⟩,
      (mem_forms b words _).mpr ⟨bits, hbits, rfl⟩, ?_⟩
    exact (formula_satisfiable_iff b bits.reverse).mpr hcover

theorem result_eq_true (b : ℕ) (words : List (List Bool)) :
    SATFormulaBatchExecution.result (forms b words) = true ↔
      ∃ container ∈ decoded b words, BoundedCover b container := by
  rw [SATFormulaBatchExecution.result_eq_true, exists_satisfiable_iff]

/-- A bound on the decoded container size bounds the exact native formula
dimension, independently of record multiplicity or ordering. -/
theorem forms_encodedSize_bound (b : ℕ) (words : List (List Bool))
    (hlen : ∀ bits ∈ words, bits.length = b ^ 6)
    (hsize : ∀ container ∈ decoded b words, container.card ≤
      2 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) *
        ComputableContainerSchedule.degree (4 * b ^ 4))
    (F : Formula) (hF : F ∈ forms b words) :
    4 * b ^ 4 ≤ F.1 ∧ F.1 ≤ ComputableContainerSchedule.encodedSize (4 * b ^ 4) := by
  obtain ⟨bits, hbits, rfl⟩ := (mem_forms b words F).mp hF
  have hc := hsize (FinMaskSelection.decode (b ^ 6) bits.reverse)
    ((mem_decoded b words _).mpr ⟨bits, hbits, rfl⟩)
  change 4 * b ^ 4 ≤ variableCount b bits.reverse ∧
    variableCount b bits.reverse ≤ ComputableContainerSchedule.encodedSize (4 * b ^ 4)
  rw [variables_eq_card b bits (hlen bits hbits)]
  refine ⟨by omega, ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 hc) (4 * b ^ 4)

private theorem indexed_width (b : ℕ) :
    ∀ i : Fin (b ^ 6), (InputIndices.indexedEdge b i).card ≤ 4 := by
  intro i
  simp

/-- This is the SAT batch's semantic contract for the actual native
container family, for every size and every retained membership mask. -/
theorem result_correct (b : ℕ) (retained : List Bool) (words : List (List Bool))
    (hfamily : decoded b words =
      OuterPreprocessingProgram.containers (InputIndices.indexedEdge b) retained) :
    SATFormulaBatchExecution.result (forms b words) = true ↔
      BoundedCover b (FinMaskSelection.decode (b ^ 6) retained) := by
  rw [result_eq_true, hfamily]
  simpa only [BoundedCover] using
    (IndexedContainerCorrectness.decision_preserved
      (InputIndices.indexedEdge b) retained (indexed_width b) (b ^ 4)).symm

/-- One eventual threshold controls the exponent of every physical formula
for every retained query mask. The physical word list may contain duplicates. -/
theorem eventually_formula_bounds :
    ∀ᶠ b : ℕ in atTop, ∀ retained : List Bool, ∀ words : List (List Bool),
      (∀ bits ∈ words, bits.length = b ^ 6) →
      decoded b words =
        OuterPreprocessingProgram.containers (InputIndices.indexedEdge b) retained →
      ∀ F ∈ forms b words,
        SAT.WidthAtMost 3 F.2 ∧ F.2.card ≤ 4 * F.1 ∧
        F.1 ≤ 5 * b ^ 6 + 4 * b ^ 4 ∧
        SparsifierRuntime.satExponent F.1 ≤ UniformRecoveryRuntime.satBudget b := by
  filter_upwards [UniformRecoveryRuntime.universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_fingerprint_parameters,
    UniformRecoveryRuntime.universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_encodedSize_bound,
    UniformRecoveryRuntime.universeSize_tendsto.eventually
      (SparsifierRuntime.eventually_satExponent_le 161 (by norm_num))]
    with b hparameters hencoded hexponent retained words hlen hfamily F hF
  have hcontainers := IndexedContainerCorrectness.large_bounds
    (InputIndices.indexedEdge b) retained (indexed_width b) hparameters.2
  have hsize : ∀ container ∈ decoded b words, container.card ≤
      2 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4) *
        ComputableContainerSchedule.degree (4 * b ^ 4) := by
    intro container hcontainer
    rw [hfamily] at hcontainer
    exact (hcontainers.2.1 container hcontainer).2.le
  have hv := forms_encodedSize_bound b words hlen hsize F hF
  have hvReal : (F.1 : ℝ) ≤ SparsifierRuntime.sparseSizeBound 161 (4 * b ^ 4) :=
    (Nat.cast_le.mpr hv.2).trans hencoded.2
  refine ⟨forms_width b words F hF, forms_density b words F hF,
    (forms_variables b words hlen F hF).2, ?_⟩
  simpa only [UniformRecoveryRuntime.satBudget,
    show (4 : ℝ) * 161 = 644 by norm_num] using hexponent F.1 hv.1 hvReal

/-- The list-count hypothesis charges every emitted container record. The
extra unit accommodates the native fallback convention without deduplication. -/
theorem eventually_shape (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ retained : List Bool, ∀ words : List (List Bool),
      (∀ bits ∈ words, bits.length = b ^ 6) →
      decoded b words =
        OuterPreprocessingProgram.containers (InputIndices.indexedEdge b) retained →
      words.length ≤ SubsetTargetProgram.targetCount (4 * b ^ 4)
        (4 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) + 1 →
      SATFamilyExecution.Shape C A d b (forms b words) := by
  filter_upwards [eventually_formula_bounds,
    UniformRecoveryRuntime.universeSize_tendsto.eventually
      ComputableContainerSchedule.eventually_entropy_budget]
    with b hformulas hentropy retained words hlen hfamily hcount
  apply SATFamilyShape.shape_of_numeric C A hC hA d b (forms b words)
  · rw [forms_length]
    have ht : SubsetTargetProgram.targetCount (4 * b ^ 4)
        (4 * ComputableContainerSchedule.fingerprintLimit (4 * b ^ 4)) <
          UniformRecoveryRuntime.branchBound b := by
      simpa only [SubsetTargetProgram.targetCount, UniformRecoveryRuntime.branchBound,
        UniformRecoveryRuntime.universeSize] using hentropy
    omega
  · exact hformulas retained words hlen hfamily

end Sudoku.SudokuContainerFormulas

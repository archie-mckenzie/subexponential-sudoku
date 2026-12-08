import Sudoku.RecoveryProgramUniform
import Sudoku.SudokuStaticFamily

/-!
# The executing recovery machine returns a Sudoku solution representation

The physical output is a membership word on the fixed arithmetic candidate
order. A successful word represents a clue-compatible exact cover, hence an
ordinary Sudoku completion. The completion existence proof is semantic; this
module does not assign a free execution cost to serializing a separate grid.
-/

namespace Sudoku.RecoveryProgramSudoku

open OAI.Algorithms.SubexponentialSAT
open BitProgram RecoveryProgram RecoveryProgramEntry RecoveryProgramMask InputIndices

/-- Read permanent candidate positions without renumbering retained bits. -/
def indexSet (m : ℕ) (positions : Finset ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val ∈ positions

@[simp] theorem mem_indexSet {m : ℕ} (positions : Finset ℕ) (i : Fin m) :
    i ∈ indexSet m positions ↔ i.val ∈ positions := by simp [indexSet]

theorem indexSet_mono (m : ℕ) {first second : Finset ℕ} (h : first ⊆ second) :
    indexSet m first ⊆ indexSet m second := by
  intro i hi
  exact (mem_indexSet second i).mpr (h ((mem_indexSet first i).mp hi))

theorem indexSet_card_le (m : ℕ) (positions : Finset ℕ) :
    (indexSet m positions).card ≤ positions.card := by
  have hsub : (indexSet m positions).image Fin.val ⊆ positions := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (mem_indexSet positions i).mp hi
  calc
    (indexSet m positions).card = ((indexSet m positions).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ positions.card := Finset.card_le_card hsub

theorem indexSet_image (m : ℕ) (chosen : Finset (Fin m)) :
    indexSet m (chosen.image Fin.val) = chosen := by
  ext i
  simp [Fin.val_injective.eq_iff]

theorem initial_position {b : ℕ} (board : Board b) (i : Fin (b ^ 6)) :
    i.val ∈ selected (compatibilityMask board) ↔ i ∈ initialAvailable board := by
  have hi : i.val < (compatibilityMask board).length := by simpa using i.isLt
  rw [mem_selected_at _ _ hi, compatibilityMask_getElem board i.val i.isLt]
  change allowed board ((candidateEquiv b).symm i) = true ↔ i ∈ initialAvailable board
  rw [allowed_eq_true, mem_initialAvailable]

theorem decode_initial {b : ℕ} (board : Board b) :
    indexSet (b ^ 6) (selected (compatibilityMask board)) = initialAvailable board := by
  ext i
  exact (mem_indexSet _ i).trans (initial_position board i)

/-- Coverage interpreted on the native fixed-position requirement universe. -/
def Covers (b : ℕ) (positions : Finset ℕ) : Prop :=
  ∀ u : Fin (4 * b ^ 4), ∃ i ∈ indexSet (b ^ 6) positions, u ∈ indexedEdge b i

/-- A complete membership word is a solution representation. The positions
name the same placements before and after recovery. -/
def RepresentsSolution {b : ℕ} (board : Board b) (mask : List Bool) : Prop :=
  mask.length = b ^ 6 ∧ IsIndexedSmallCover board (indexSet (b ^ 6) (selected mask))

theorem represents_hasSolution {b : ℕ} (board : Board b) (mask : List Bool)
    (h : RepresentsSolution board mask) : ∃ f : Completion b, IsSolution board f :=
  (hasSolution_iff_indexedSmallCover board).mpr ⟨_, h.2⟩

variable {b r s l : ℕ}

/-- This is the correctness obligation of the executing decision backend,
restricted exactly to candidate subsets permitted by the board's clues. -/
def LocalCorrect (board : Board b) (backend : List Bool → Bool) : Prop :=
  ∀ available ⊆ selected (compatibilityMask board),
    backend (maskOf (b ^ 6) available) = true ↔
      ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧ Covers b chosen

theorem maskOf_eq_encode_indexSet (m : ℕ) (positions : Finset ℕ) :
    maskOf m positions =
      SqrtLog.Squarefree.encodeMask (indexSet m positions) := by
  rw [SqrtLog.Squarefree.encodeMask, List.ofFn_eq_map]
  unfold maskOf
  rw [← List.map_coe_finRange m, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp_def]

/-- The native indexed Set Cover specification implies exactly the local
mask specification used by the executing recovery controller. -/
theorem localCorrect_of_indexed (board : Board b) (backend : List Bool → Bool)
    (hcorrect : ∀ available ⊆ initialAvailable board,
      backend (SqrtLog.Squarefree.encodeMask available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧
          ∀ u : Fin (4 * b ^ 4), ∃ i ∈ chosen, u ∈ indexedEdge b i) :
    LocalCorrect board backend := by
  intro available havailable
  have hdecoded : indexSet (b ^ 6) available ⊆ initialAvailable board := by
    have hd := indexSet_mono (b ^ 6) havailable
    rwa [decode_initial board] at hd
  rw [maskOf_eq_encode_indexSet, hcorrect _ hdecoded]
  constructor
  · rintro ⟨chosen, hsub, hcard, hcover⟩
    refine ⟨chosen.image Fin.val, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact (mem_indexSet available i).mp (hsub hi)
    · rw [Finset.card_image_of_injective _ Fin.val_injective]
      exact hcard
    · simpa only [Covers, indexSet_image] using hcover
  · rintro ⟨chosen, hsub, hcard, hcover⟩
    exact ⟨indexSet (b ^ 6) chosen, indexSet_mono _ hsub,
      (indexSet_card_le _ _).trans hcard, hcover⟩

theorem solve_represents (board : Board b) (backend : List Bool → Bool)
    (hcorrect : LocalCorrect board backend) (result : List Bool)
    (hresult : RecoveryProgramSemantics.solve backend (compatibilityMask board) = some result) :
    RepresentsSolution board result := by
  have hlocal : ∀ available ⊆ selected (compatibilityMask board),
      backend (maskOf (compatibilityMask board).length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧ Covers b chosen := by
    simpa only [LocalCorrect, compatibilityMask_length] using hcorrect
  obtain ⟨hsub, hcard, hcover⟩ := RecoveryProgramSemantics.solve_some_correct backend
    (compatibilityMask board) result (b ^ 4) (Covers b) hlocal hresult
  refine ⟨?_, ?_, hcover, (indexSet_card_le _ _).trans hcard⟩
  · simpa only [compatibilityMask_length] using
      RecoveryProgramSemantics.solve_some_length backend (compatibilityMask board) result hresult
  · have hd := indexSet_mono (b ^ 6) hsub
    rwa [decode_initial board] at hd

theorem hasSolution_iff_positionsCover (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ chosen ⊆ selected (compatibilityMask board),
        chosen.card ≤ b ^ 4 ∧ Covers b chosen := by
  rw [hasSolution_iff_indexedSmallCover]
  constructor
  · rintro ⟨chosen, hsub, hcover, hcard⟩
    refine ⟨chosen.image Fin.val, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact (initial_position board i).mpr (hsub hi)
    · rw [Finset.card_image_of_injective _ Fin.val_injective]
      exact hcard
    · simpa only [Covers, indexSet_image] using hcover
  · rintro ⟨chosen, hsub, hcard, hcover⟩
    refine ⟨indexSet (b ^ 6) chosen, ?_, hcover, (indexSet_card_le _ _).trans hcard⟩
    have hd := indexSet_mono (b ^ 6) hsub
    rwa [decode_initial board] at hd

theorem solve_none_iff (board : Board b) (backend : List Bool → Bool)
    (hcorrect : LocalCorrect board backend) :
    RecoveryProgramSemantics.solve backend (compatibilityMask board) = none ↔
      ¬ ∃ f : Completion b, IsSolution board f := by
  have hlocal : ∀ available ⊆ selected (compatibilityMask board),
      backend (maskOf (compatibilityMask board).length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ b ^ 4 ∧ Covers b chosen := by
    simpa only [LocalCorrect, compatibilityMask_length] using hcorrect
  rw [RecoveryProgramSemantics.solve_none_iff backend (compatibilityMask board)
    (b ^ 4) (Covers b) hlocal, hasSolution_iff_positionsCover]

/-- An actual primitive tape execution returns the full membership mask
representing a Sudoku solution. Its decision program must have an actual
source trace on each queried mask; no set-cover oracle is executed for free. -/
theorem primitive_recovers (p : Program r s l) (board : Board b) (ctx result : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend (b ^ 6) T)
    (hcorrect : LocalCorrect board backend)
    (hresult : RecoveryProgramSemantics.solve backend (compatibilityMask board) = some result) :
    ∃ c : (RecoveryProgramPrimitive.machine p).Cfg,
      Computation.RunsIn (RecoveryProgramPrimitive.machine p).step
        (RecoveryProgramPrimitive.runtime p ctx (b ^ 6) T)
        ((RecoveryProgramPrimitive.machine p).init
          (inputWord ctx (compatibilityMask board))) c ∧
      c.state = .inl true ∧
      c.tapes (output s) = Turing.Tape.mk₁ ((true :: result).map some) ∧
      RepresentsSolution board result ∧ ∃ f : Completion b, IsSolution board f := by
  have hs : SourceContract p ctx backend (compatibilityMask board).length T := by
    simpa only [compatibilityMask_length] using hsource
  obtain ⟨c, hc, hstate, hout⟩ := RecoveryProgramPrimitive.word_execution
    p ctx (compatibilityMask board) backend T hs
  rw [RecoveryProgramSemantics.outputWire_of_some backend (compatibilityMask board)
    result hresult] at hout
  have hb : backend (compatibilityMask board) = true := by
    simp only [RecoveryProgramSemantics.solve] at hresult
    split at hresult
    · assumption
    · simp at hresult
  rw [hb] at hstate
  have hrep := solve_represents board backend hcorrect result hresult
  exact ⟨c, by simpa only [compatibilityMask_length] using hc, hstate, hout,
    hrep, represents_hasSolution board result hrep⟩

theorem primitive_rejects (p : Program r s l) (board : Board b) (ctx : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend (b ^ 6) T)
    (hcorrect : LocalCorrect board backend)
    (hresult : RecoveryProgramSemantics.solve backend (compatibilityMask board) = none) :
    ∃ c : (RecoveryProgramPrimitive.machine p).Cfg,
      Computation.RunsIn (RecoveryProgramPrimitive.machine p).step
        (RecoveryProgramPrimitive.runtime p ctx (b ^ 6) T)
        ((RecoveryProgramPrimitive.machine p).init
          (inputWord ctx (compatibilityMask board))) c ∧
      c.state = .inl false ∧ c.tapes (output s) = Turing.Tape.mk₁ [some false] ∧
      ¬ ∃ f : Completion b, IsSolution board f := by
  have hs : SourceContract p ctx backend (compatibilityMask board).length T := by
    simpa only [compatibilityMask_length] using hsource
  obtain ⟨c, hc, hstate, hout⟩ := RecoveryProgramPrimitive.word_execution
    p ctx (compatibilityMask board) backend T hs
  rw [RecoveryProgramSemantics.outputWire_of_none backend (compatibilityMask board) hresult] at hout
  have hb : backend (compatibilityMask board) = false := by
    cases h : backend (compatibilityMask board)
    · rfl
    · simp [RecoveryProgramSemantics.solve, h] at hresult
  rw [hb] at hstate
  exact ⟨c, by simpa only [compatibilityMask_length] using hc, hstate, hout,
    (solve_none_iff board backend hcorrect).mp hresult⟩

/-- A single runtime function bounds physical solution recovery uniformly
over every board and every adaptive query, once the fixed decision program's
source executions and correctness have been supplied. -/
theorem uniform_solver_from_source (p : Program r s l) (T L : ℕ → ℕ)
    (hT : RecoveryProgramRuntime.LogSubexponential T)
    (hL : RecoveryProgramRuntime.LogSubexponential L) :
    ∃ R : ℕ → ℕ, RecoveryProgramRuntime.LogSubexponential R ∧
      ∀ (order : ℕ) (board : Board order) (ctx : List Bool) (backend : List Bool → Bool),
        ctx.length ≤ L order → SourceContract p ctx backend (order ^ 6) (T order) →
        LocalCorrect board backend →
        ∃ c : (RecoveryProgramPrimitive.machine p).Cfg,
          Computation.RunsIn (RecoveryProgramPrimitive.machine p).step (R order)
            ((RecoveryProgramPrimitive.machine p).init
              (inputWord ctx (compatibilityMask board))) c ∧
          match RecoveryProgramSemantics.solve backend (compatibilityMask board) with
          | none => c.state = .inl false ∧
              c.tapes (output s) = Turing.Tape.mk₁ [some false] ∧
              ¬ ∃ f : Completion order, IsSolution board f
          | some result => c.state = .inl true ∧
              c.tapes (output s) = Turing.Tape.mk₁ ((true :: result).map some) ∧
              RepresentsSolution board result := by
  refine ⟨RecoveryProgramRuntime.runtime 7 s r T L,
    RecoveryProgramRuntime.runtime_subexponential 7 s r T L hT hL, ?_⟩
  intro order board ctx backend hctx hsource hcorrect
  have hbound : RecoveryProgramPrimitive.runtime p ctx (order ^ 6) (T order) ≤
      RecoveryProgramRuntime.runtime 7 s r T L order :=
    RecoveryProgramRuntime.sourceBound_le_runtime 7 s r T L order (order ^ 6)
      (T order) ctx.length le_rfl le_rfl hctx
  cases hresult : RecoveryProgramSemantics.solve backend (compatibilityMask board) with
  | none =>
    obtain ⟨c, hc, hs, ho, hnone⟩ := primitive_rejects p board ctx backend
      (T order) hsource hcorrect hresult
    exact ⟨c, hc.mono hbound, hs, ho, hnone⟩
  | some result =>
    obtain ⟨c, hc, hs, ho, hrep, _⟩ := primitive_recovers p board ctx result backend
      (T order) hsource hcorrect hresult
    exact ⟨c, hc.mono hbound, hs, ho, hrep⟩

end Sudoku.RecoveryProgramSudoku

import Sudoku.PreprocessingBits
import OAI.Algorithms.SubexponentialSAT.CounterPrograms
import Mathlib.Data.List.OfFn

/-!
# Full-universe mask keys for cover tables

The identity indexing of `Fin n` gives exact set keys, including the empty
set test used by the concrete table initializer. Leading zero bits are kept;
key equality is equality of fixed-width words, not a free normalization.
-/

namespace Sudoku.SmallCoverMaskSemantics

open OAI.Algorithms.SubexponentialSAT

theorem isZero_iff_all_false (bits : List Bool) :
    CounterPrograms.isZero bits = true ↔ ∀ bit ∈ bits, bit = false := by
  induction bits with
  | nil => simp [CounterPrograms.isZero]
  | cons bit rest ih => cases bit <;> simp [CounterPrograms.isZero, ih]

theorem mask_zero_iff {n : ℕ} (s : Finset (Fin n)) :
    CounterPrograms.isZero (PreprocessingBits.mask id s) = true ↔ s = ∅ := by
  rw [isZero_iff_all_false]
  simp only [PreprocessingBits.mask, List.forall_mem_ofFn_iff, Function.id_def,
    decide_eq_false_iff_not, Finset.eq_empty_iff_forall_notMem]

theorem mask_injective (n : ℕ) :
    Function.Injective (PreprocessingBits.mask (id : Fin n → Fin n)) := by
  intro s t h
  have hf : (fun i : Fin n => decide (i ∈ s)) = fun i : Fin n => decide (i ∈ t) :=
    List.ofFn_injective h
  ext i
  have hi := congrFun hf i
  exact decide_eq_decide.mp hi

theorem mask_eq_iff {n : ℕ} (s t : Finset (Fin n)) :
    PreprocessingBits.mask id s = PreprocessingBits.mask id t ↔ s = t :=
  (mask_injective n).eq_iff

end Sudoku.SmallCoverMaskSemantics

import Sudoku.Digits.Bounds.LeafRateSAT
import Sudoku.Digits.Recovery.DigitMask
import Sudoku.Digits.Bounds.LeafCount

/-! Uniform SAT instruction traces for the leaves of every recovery query. The
width contract allows any relabeling of the leaf and up to one extra variable
per Sudoku requirement. The cardinality bound counts retained global placement
indices, regardless of the clues that produced the query. -/
namespace Sudoku.Frontier.DigitMaskBudget

open OAI.Algorithms.SubexponentialSAT BitProgram
open Filter SparseSchedule SparsifierRuntime
open LeafRateDigitRecords (indices leafOfRecord)
open LeafRateDigitsSudoku (variableCount)
open DigitLeafCount (universeSize)

private theorem universe_top : Tendsto universeSize atTop atTop :=
  tendsto_atTop_mono (fun b => by dsimp [universeSize]; omega)
    (tendsto_pow_atTop (by decide : 4 ≠ 0))

/-- A bound for arbitrary words, including short or repeated masks. -/
theorem variables_poly (k : ℕ) (hk : 0 < k) (b : ℕ) (w : List Bool) (v : ℕ)
    (h : v ≤ universeSize b + variableCount k (leafOfRecord b w)) :
    v + 1 ≤ (5*k+5)*(b+1)^6 := by
  have hvars := LeafRateDigitsSudoku.variables_poly k hk (DigitMask.blank b)
    (leafOfRecord b w) (DigitMask.leaf_subset b (indices b w))
  have h4 : b^4 ≤ (b+1)^6 :=
    (Nat.pow_le_pow_left (by omega : b ≤ b+1) _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hn : universeSize b ≤ 4*(b+1)^6 := Nat.mul_le_mul_left _ h4
  calc v + 1 ≤ 4*(b+1)^6 + (5*k+1)*(b+1)^6 := by omega
       _ = _ := by ring

/-- The actual serialized CNF fits a board-size polynomial at each fixed
digit count. Its length is included when moving an answer between programs. -/
theorem formula_bits_poly (k : ℕ) (hk : 0 < k) (b : ℕ) (w : List Bool) (v : ℕ)
    (F : SAT.CNF (Fin v)) (hw : SAT.WidthAtMost (max 3 (2*k)) F)
    (hv : v ≤ universeSize b + variableCount k (leafOfRecord b w)) :
    let width := max 3 (2*k)
    (Encoding.encodeCNF F).length + 1 ≤
      ((3+(4+8*width)*2^width)*(5*k+5)^(width+1)) * (b+1)^(6*(width+1)) := by
  let width := max 3 (2*k)
  have h := Nat.pow_le_pow_left (variables_poly k hk b w v hv) (width+1)
  have h' := (LeafRateSAT.formula_bits_poly F hw).trans
    (Nat.mul_le_mul_left (3+(4+8*width)*2^width) h)
  simpa only [mul_pow, ← pow_mul, mul_assoc, width, Encoding.formulaBitLength] using h'

noncomputable def work (k b : ℕ) : ℝ :=
  (universeSize b : ℝ) * LeafRateDigits.rate k (universeSize b)

/-- The container sparsity cap applies to every surviving word of every query.
The maximum SAT scale is uniform in the variable labeling and the query mask. -/
theorem eventually_exponent (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ (w : List Bool) (v : ℕ),
      v ≤ universeSize b + variableCount k (leafOfRecord b w) →
      (indices b w).card ≤ 2 * LeafRateDigitSchedule.ell k (universeSize b) *
        LeafRateDigitSchedule.degree k (universeSize b) →
      satExponent v ≤ (4*(259*(k:ℝ)+1)) * work k b := by
  let C := 259 * (k:ℝ) + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
  filter_upwards [LeafRateDigitsSudoku.eventually_variables_of_card k hk,
    universe_top.eventually (LeafRateDigits.eventually_digit_sat_le k hk C hC),
    (logSize_tendsto_atTop.comp universe_top).eventually_ge_atTop 1]
    with b hvars hsat hL w v hv hcard
  let n := universeSize b
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  let X := (logSize n) ^ (3/(2*(k:ℝ)+6))
  have hx : 1 ≤ X := Real.one_le_rpow hL (by positivity)
  have hbase : (n : ℝ) ≤ n * X := by simpa using mul_le_mul_of_nonneg_left hx hn
  have hleaf : (leafOfRecord b w).card ≤ 2 * LeafRateDigitSchedule.ell k n * LeafRateDigitSchedule.degree k n :=
    (LeafRateDigitDecode.card_leaf_le _).trans hcard
  have hlocal := hvars (DigitMask.blank b) _ (DigitMask.leaf_subset b (indices b w)) hleaf
  change (variableCount k (leafOfRecord b w) : ℝ) ≤ 259*(k:ℝ)*n*X at hlocal
  have hvr : (v:ℝ) ≤ n + variableCount k (leafOfRecord b w) := by exact_mod_cast hv
  have hcap : (v:ℝ) ≤ C*n*X := by
    unfold C
    linarith only [hvr,hbase,hlocal]
  have h := hsat v hcap
  simpa only [work, C, mul_assoc] using h

/-- A fixed finite SAT instruction table accepts arbitrary fixed-width leaf
formulas. For the records emitted at large sizes, all traces additionally
meet a common time bound. Preservation of this per-call bound under
repetition permits the batch controller to charge each list entry. -/
theorem exists_source (k : ℕ) (hk : 0 < k) :
    ∃ l : ℕ, ∃ p : Program 80 1220 l, ∃ C A : ℝ, ∃ d : ℕ,
      0 < C ∧ 0 < A ∧
      (∀ v : ℕ, ∀ F : SAT.CNF (Fin v), SAT.WidthAtMost (max 3 (2*k)) F →
        ∃ t : ℕ, ∃ final : StructuredProgram.State 80 1220,
          Trace p t (initial p (Encoding.encodeCNF F)) (final.withPC none) ∧
          final.stacks p.outputStack = [decide (0 < SAT.count F)]) ∧
      ∀ᶠ b : ℕ in atTop, ∀ (w : List Bool) (v : ℕ) (F : SAT.CNF (Fin v)),
        SAT.WidthAtMost (max 3 (2*k)) F →
        v ≤ universeSize b + variableCount k (leafOfRecord b w) →
        (indices b w).card ≤ 2 * LeafRateDigitSchedule.ell k (universeSize b) *
          LeafRateDigitSchedule.degree k (universeSize b) →
        ∃ t : ℕ, ∃ final : StructuredProgram.State 80 1220,
          Trace p t (initial p (Encoding.encodeCNF F)) (final.withPC none) ∧
          final.stacks p.outputStack = [decide (0 < SAT.count F)] ∧
          (t:ℝ) ≤ C*((b:ℝ)+1)^d * Real.exp (A * work k b) := by
  obtain ⟨l,p,C,A,d,hC,hA,_,run⟩ := LeafRateSAT.source_fixed (max 3 (2*k))
    (le_trans (by decide : 2 ≤ 3) (le_max_left ..))
  refine ⟨l,p,C*(5*(k:ℝ)+5)^d,A*(4*(259*(k:ℝ)+1)),6*d,by positivity,by positivity,?_,?_⟩
  · intro v F hw
    obtain ⟨t,final,ht,hout,_,_⟩ := run v F hw
    exact ⟨t,final,ht,hout⟩
  · filter_upwards [eventually_exponent k hk] with b he w v F hw hv hcard
    obtain ⟨t,final,ht,hout,_,htime⟩ := run v F hw
    refine ⟨t,final,ht,hout,htime.trans ?_⟩
    have hpoly : (v:ℝ)+1 ≤ (5*(k:ℝ)+5)*((b:ℝ)+1)^6 := by
      exact_mod_cast variables_poly k hk b w v hv
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpoly d) hC.le
    have he' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (he w v hv hcard) hA.le)
    rw [mul_pow, ← pow_mul, ← mul_assoc] at hp
    rw [← mul_assoc] at he'
    exact mul_le_mul hp he' (Real.exp_nonneg _) (by positivity)

end Sudoku.Frontier.DigitMaskBudget

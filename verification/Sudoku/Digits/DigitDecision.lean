import Sudoku.Digits.Decision.Costs
import Sudoku.Digits.Decision.Total
import Sudoku.Digits.Bounds.DigitMaskBudget
import Sudoku.Digits.DigitRecovery

/-! One finite instruction table composes the generator, physical mask encoder,
and fixed-width SAT solver on the recovery controller's query word. Both the
correctness argument and the uniform cost use the very same list of records. -/
namespace Sudoku.Frontier.DigitDecision

open Filter OAI.Algorithms.SubexponentialSAT BitProgram
open DigitDecisionInterface DigitDecisionTotal
open DigitLeafCount (universeSize)

set_option maxRecDepth 2048

/-- On every sufficiently large board the actual execution, including native
record framing and workspace resets, has the fixed-digit envelope. -/
theorem backend (k : ℕ) (hk : 0 < k) (g : Generator k) (e : Encoder k) :
    DigitRecovery.Backend k := by
  classical
  obtain ⟨l, p, C, A, d, hC, hA, hall, hsat⟩ := DigitMaskBudget.exists_source k hk
  let K : ℝ := DigitBatch.overhead g.r g.s e.r e.s 80 1220
  have hK : 0 < K := by dsimp [K, DigitBatch.overhead]; positivity
  obtain ⟨C', A', d', hC', hA', hbound⟩ := DigitDecisionCosts.cost g e hK hC hA d
  refine ⟨_, _, _, DigitBatch.program g.program e.program p, C', A', d',
    hC'.le, hA'.le, total hk g e p hall, ?_⟩
  have hvalid : ∀ᶠ b : ℕ in atTop, 0 < LeafRateDigitSchedule.ell k (universeSize b) ∧
      4 * LeafRateDigitSchedule.ell k (universeSize b) ≤ universeSize b :=
    by simpa only [UniformRecoveryRuntime.universeSize, universeSize] using
        UniformRecoveryRuntime.universeSize_tendsto.eventually (LeafRateDigitSchedule.eventually_valid k hk)
  filter_upwards [hvalid, hsat, hbound, DigitDecisionCosts.eventually_count k hk] with b hv hs hb hc
  intro nb mask hn hl hm
  obtain ⟨ws, t, f, ht, ho, htime, hlen, hfam, hcount⟩ := g.source b nb mask hn hl hm
  let input := SudokuRecoveryInputProgram.context b nb ++ mask
  let E : ℝ := (e.coeff * (b+1)^e.power : ℕ)
  let S : ℝ := C * ((b:ℝ)+1)^d * Real.exp (A * work k b)
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have outer : DigitBatch.WordRun g.program input (ProgramEncoding.encodeRecords ws) (g.bound b : ℝ) :=
    ⟨t, f, ht, ho, Nat.cast_le.mpr htime⟩
  have enc (w) (hw : w ∈ ws) : DigitBatch.WordRun e.program w.reverse (wire e b w) E := by
    obtain ⟨u, z, hu, hz, hcost⟩ := e.source b w (hlen w hw)
    exact ⟨u, z, hu, hz, Nat.cast_le.mpr hcost⟩
  have sat (w) (hw : w ∈ ws) : DigitBatch.HeadRun p (wire e b w) (bit e b w) S := by
    have hcard := (DigitMask.record_bounds b _ hv.1 hv.2 mask ws hfam w hw).2.le
    obtain ⟨u, z, hu, hz, hcost⟩ := hs w _ (e.formula b w) (e.width b w (hlen w hw))
      (e.size b w (hlen w hw)) hcard
    exact ⟨u, z, hu, by rw [hz]; rfl, hcost⟩
  obtain ⟨u, z, hu, hz, hcost⟩ := DigitBatch.source_trace g.program e.program p input ws
    (wire e b) (bit e b) (b^6) (g.bound b : ℝ) E S (Nat.cast_nonneg _) hE hS hlen outer enc sat
  refine ⟨u, ⟨z, hu, by rw [hz, any_correct hk e b mask ws hlen hfam]; rfl⟩, ?_⟩
  have hi := Nat.cast_le (α := ℝ).mpr (NativeSudokuDecisionExecution.query_length b nb mask hl hm)
  have hN := hc ws.length hcount
  have hstep : 0 ≤ 1 + ((b^6:ℕ):ℝ) + E + S := by positivity
  have hmid : K * (1 + (g.bound b:ℝ) + (input.length:ℝ) + ((ws.length:ℝ)+1)*
      (1 + ((b^6:ℕ):ℝ) + E + S)) ≤
      K * (1 + (g.bound b:ℝ) + (DecisionPreprocessingRuntime.inputLength b:ℝ) +
        (Real.exp ((16 * 8^k : ℝ) * work k b) + 1) * (1 + ((b^6:ℕ):ℝ) + E + S)) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl _) hi)
      (mul_le_mul_of_nonneg_right (add_le_add hN (le_refl 1)) hstep)) hK.le
  apply (hcost.trans hmid).trans
  simpa only [E, S, work, universeSize, UniformRecoveryRuntime.universeSize, mul_assoc] using hb

end Sudoku.Frontier.DigitDecision

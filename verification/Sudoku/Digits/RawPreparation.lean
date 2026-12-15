import Sudoku.Digits.Parameters.Bank
import Sudoku.Digits.Containers.Generator

/-! One fixed container generator for each digit count, starting on the ordinary
one-word query of the solution recovery program. Both the parameter construction
and the mask preparation branch are charged on every call. -/
namespace Sudoku.Frontier.RawPreparation

open OAI.Algorithms.SubexponentialSAT BitProgram Filter
open LeafRateDigitSchedule (ell degree)
open OuterPreprocessingPorts (Data Word)

abbrev program (k : ℕ) := RawProgram.program (DigitParamBank.program k)

abbrev sourceBudget (k : ℕ) := RawProgram.sourceBudget (DigitParamBank.timeBound k) k

abbrev queryBound (k : ℕ) := RawProgram.queryBound (DigitParamBank.timeBound k) k

theorem source_correct (k : ℕ) {m N : ℕ} (edge : Fin m → Finset (Fin N))
    (size masks retained : Word) (hsize : BinaryArithmetic.toNat size = N)
    (hlen : retained.length = m) (hwidth : ∀ i, (edge i).card ≤ 4) :
    ∃ final : Data, RawOuter.Result (ell k N) (degree k N) edge masks retained final ∧
      RunsIn (program k) (sourceBudget k m N size.length masks.length
        (OuterPreprocessingProgram.weighted edge).length)
        (initial (program k) (OuterPreprocessingProgram.input size masks
          (OuterPreprocessingProgram.weighted edge) retained)) (final.withPC none) :=
  RawProgram.source_correct _ k _ (DigitParamBank.binarySpec k) edge size masks retained hsize hlen hwidth

theorem query_source (k b : ℕ) (nb mask : Word) (hn : BinaryArithmetic.toNat nb = 4*b^4)
    (hnb : nb.length ≤ 4*b^4+1) (hm : mask.length = b^6) :
    ∃ final : Data, RawOuter.Result (ell k (4*b^4)) (degree k (4*b^4))
      (InputIndices.indexedEdge b) (Encoding.encodeList id (InputIndices.allRecords b)) mask final ∧
      RunsIn (program k) (queryBound k b)
        (initial (program k) (SudokuRecoveryInputProgram.context b nb ++ mask)) (final.withPC none) :=
  RawProgram.query_source _ k _ (DigitParamBank.binarySpec k) b nb mask hn hnb hm

theorem eventually_queryBound_le (k : ℕ) (hk : 0 < k) :
    ∃ C d : ℕ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, (queryBound k b : ℝ) ≤
      C*((b:ℝ)+1)^d * Real.exp ((48*(16*8^k):ℝ) * ((4*b^4 : ℕ) : ℝ) *
        LeafRateDigits.rate k (4*b^4)) :=
  RawProgram.eventually_queryBound_le k hk _ (DigitParamBank.timeBound_poly k)

theorem generator_exists (k : ℕ) (hk : 0 < k) :
    Nonempty (DigitDecisionInterface.Generator k) :=
  ⟨RawGenerator.ofBank k hk _ _ (DigitParamBank.binarySpec k) (DigitParamBank.timeBound_poly k)⟩

end Sudoku.Frontier.RawPreparation

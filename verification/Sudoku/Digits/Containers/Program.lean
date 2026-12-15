import Sudoku.Digits.Containers.Prelude
import Sudoku.Digits.Containers.Header
import Sudoku.Digits.Containers.Budget
import Sudoku.SudokuRecoveryContextABI

/-! Assemble the digit-schedule container program from an executing binary
parameter bank. The external input is the unmodified recovery query word. -/
namespace Sudoku.Frontier.RawProgram

open OAI.Algorithms.SubexponentialSAT BitProgram Filter
open LeafRateDigitSchedule (ell degree)
open OuterPreprocessingPorts (Data Word)

variable {l : ℕ}

abbrev program (p : Program 8 22 l) :=
  RawOuter.program (RawPrelude.command (RawUnary.program p))

def sourceBudget (T : ℕ → ℕ → ℕ) (k m n L LM LW : ℕ) : ℕ :=
  RawOuter.sourceBudget (ell k n) (degree k n) (RawParameterStage.bound (RawUnary.timeBound T) n L)
    (L + RawUnary.timeBound T n L) m n L LM LW

def queryBound (T : ℕ → ℕ → ℕ) (k b : ℕ) : ℕ :=
  RawBudget.bound k b (RawHeader.stageTime T b) (RawHeader.storage T b)

theorem source_correct (p : Program 8 22 l) (k : ℕ) (T : ℕ → ℕ → ℕ)
    (hp : RawUnary.BinarySpec p (ell k) (degree k) T) {m N : ℕ}
    (edge : Fin m → Finset (Fin N)) (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ i, (edge i).card ≤ 4) :
    ∃ final : Data, RawOuter.Result (ell k N) (degree k N) edge masks retained final ∧
      RunsIn (program p) (sourceBudget T k m N size.length masks.length
        (OuterPreprocessingProgram.weighted edge).length)
        (initial (program p) (OuterPreprocessingProgram.input size masks
          (OuterPreprocessingProgram.weighted edge) retained)) (final.withPC none) := by
  have hsmall (n : ℕ) : ell k n ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) _
  have hu : RawParameterStage.Source (RawUnary.program p) (ell k) (degree k) (RawUnary.timeBound T) :=
    RawUnary.source_correct p _ _ T hp hsmall
  exact RawOuter.source_correct (RawPrelude.correct (RawUnary.program p) rfl hu)
    edge size masks retained hsize hlen hwidth

theorem query_source (p : Program 8 22 l) (k : ℕ) (T : ℕ → ℕ → ℕ)
    (hp : RawUnary.BinarySpec p (ell k) (degree k) T)
    (b : ℕ) (nb mask : Word) (hn : BinaryArithmetic.toNat nb = 4*b^4)
    (hnb : nb.length ≤ 4*b^4+1) (hm : mask.length = b^6) :
    ∃ final : Data, RawOuter.Result (ell k (4*b^4)) (degree k (4*b^4))
      (InputIndices.indexedEdge b) (Encoding.encodeList id (InputIndices.allRecords b)) mask final ∧
      RunsIn (program p) (queryBound T k b)
        (initial (program p) (SudokuRecoveryInputProgram.context b nb ++ mask)) (final.withPC none) := by
  obtain ⟨final, hf, hr⟩ := source_correct p k T hp (InputIndices.indexedEdge b) nb
    (Encoding.encodeList id (InputIndices.allRecords b)) mask hn hm
    (fun i => (InputIndices.indexedEdge_card b i).le)
  have h := RawHeader.padded T b nb.length hnb
  rw [SudokuRecoveryContextABI.context_append_mask]
  exact ⟨final, hf, hr.mono (RawBudget.sourceCost_le k b nb hnb h.1 h.2)⟩

theorem eventually_queryBound_le (k : ℕ) (hk : 0 < k) (T : ℕ → ℕ → ℕ)
    (h : ∃ C d : ℕ, ∀ n L, T n L ≤ C * (n+L+16)^d) :
    ∃ C d : ℕ, 0 < C ∧ ∀ᶠ b : ℕ in atTop, (queryBound T k b : ℝ) ≤
      C*((b:ℝ)+1)^d * Real.exp ((48*(16*8^k):ℝ) * ((4*b^4 : ℕ) : ℝ) *
        LeafRateDigits.rate k (4*b^4)) := by
  obtain ⟨ht, hw⟩ := RawHeader.polynomial T h
  exact RawBudget.eventually_bound k hk ht hw

end Sudoku.Frontier.RawProgram

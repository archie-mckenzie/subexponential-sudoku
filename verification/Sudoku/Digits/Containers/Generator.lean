import Sudoku.Digits.Containers.Program
import Sudoku.Digits.Decision.Interface

/-! The raw-to-container trace in the interface used by the batch decision
program, including the output order and the uniform time bound. -/
namespace Sudoku.Frontier.RawGenerator

open OAI.Algorithms.SubexponentialSAT BitProgram
open LeafRateDigitSchedule (ell degree)
open Filter

def ofBank {l : ℕ} (k : ℕ) (hk : 0 < k) (p : Program 8 22 l) (T : ℕ → ℕ → ℕ)
    (hbin : RawUnary.BinarySpec p (ell k) (degree k) T)
    (hpoly : ∃ C d : ℕ, ∀ n L, T n L ≤ C * (n+L+16)^d) :
    DigitDecisionInterface.Generator k where
  r := 40
  s := 160
  l := _
  program := RawProgram.program p
  bound := RawProgram.queryBound T k
  growth := by
    obtain ⟨C, d, _, hb⟩ := RawProgram.eventually_queryBound_le k hk T hpoly
    refine ⟨C, (48*(16*8^k):ℝ), d, by positivity, by positivity, ?_⟩
    simpa only [DigitDecisionInterface.work, DigitLeafCount.universeSize, mul_assoc] using hb
  source := by
    intro b nb mask hv hl hm
    obtain ⟨f, hres, t, ht, hr⟩ := RawProgram.query_source p k T hbin b nb mask hv hl hm
    obtain ⟨ws, ho, hc, hw, heq⟩ := hres.records
    exact ⟨ws, t, f, hr, ho, ht, hw, heq, hc⟩

end Sudoku.Frontier.RawGenerator

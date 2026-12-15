import Sudoku.NativeSudokuDecision
import Sudoku.SudokuSolverPipeline

/-! Pass from exact traces on the finite collection of permitted recovery
queries to a single bound uniform in both the binary header and the mask. -/
namespace Sudoku.Frontier.DigitRecoveryBound

open OAI.Algorithms.SubexponentialSAT BitProgram Filter

variable {r s l : ℕ}

/-- Exact instruction count on the existing board-preparation and recovery ABI. -/
def QueryTrace (p : Program r s l) (b : ℕ) (nb mask : List Bool) (t : ℕ) : Prop :=
  ∃ f : StructuredProgram.State r s,
    Trace p t (initial p (SudokuRecoveryInputProgram.context b nb ++ mask)) (f.withPC none) ∧
    (f.stacks p.outputStack).head? = some (NativeSudokuDecision.answer b mask)

def Total (p : Program r s l) : Prop :=
  ∀ (b : ℕ) (nb mask : List Bool),
    BinaryArithmetic.toNat nb = 4*b^4 → nb.length ≤ 4*b^4+1 → mask.length = b^6 →
    ∃ t, QueryTrace p b nb mask t

def Timed (p : Program r s l) (bound : ℕ → ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ nb mask : List Bool,
    BinaryArithmetic.toNat nb = 4*b^4 → nb.length ≤ 4*b^4+1 → mask.length = b^6 →
    ∃ t, QueryTrace p b nb mask t ∧ (t : ℝ) ≤ bound b

/-- The maximum is over actual halting times and occurs only in the proof.
The same program works across the finite prefix and the asymptotic range. -/
theorem uniform {p : Program r s l} {bound : ℕ → ℝ}
    (htotal : Total p) (htimed : Timed p bound)
    (hbound : ∀ᶠ b : ℕ in atTop, 0 ≤ bound b) :
    ∃ T : ℕ → ℕ, SudokuSolverPipeline.DecisionContract p T ∧
      ∀ᶠ b : ℕ in atTop, (T b : ℝ) ≤ bound b := by
  classical
  let : ∀ b, Fintype (DecisionQueryDomain.Query b) := DecisionQueryDomain.queryFintype
  have halts (b : ℕ) (q : DecisionQueryDomain.Query b) :
      ∃ t, QueryTrace p b (DecisionQueryDomain.header q) (DecisionQueryDomain.mask q) t :=
    htotal b _ _ (DecisionQueryDomain.header_value q) (DecisionQueryDomain.header_length q)
      (DecisionQueryDomain.mask_length q)
  let steps := fun b (q : DecisionQueryDomain.Query b) => Nat.find (halts b q)
  let T := fun b => (Finset.univ : Finset (DecisionQueryDomain.Query b)).sup (steps b)
  refine ⟨T, ?_, ?_⟩
  · intro b board nb hv hl
    refine ⟨NativeSudokuDecision.answer b, ?_, NativeSudokuDecision.localCorrect board⟩
    intro mask hm
    let q := DecisionQueryDomain.ofWords b nb mask hv hl hm
    obtain ⟨f, ht, hout⟩ := Nat.find_spec (halts b q)
    exact ⟨steps b q, f, ht, Finset.le_sup (f := steps b) (Finset.mem_univ q), hout⟩
  · filter_upwards [htimed, hbound] with b hb hpos
    have cap : T b ≤ ⌊bound b⌋₊ := by
      apply Finset.sup_le
      intro q _
      obtain ⟨t, ht, hcost⟩ := hb _ _ (DecisionQueryDomain.header_value q)
        (DecisionQueryDomain.header_length q) (DecisionQueryDomain.mask_length q)
      exact (Nat.find_min' (halts b q) ht).trans (Nat.le_floor hcost)
    exact (Nat.cast_le.mpr cap).trans (Nat.floor_le hpos)

end Sudoku.Frontier.DigitRecoveryBound

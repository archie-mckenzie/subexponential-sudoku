import Sudoku.Digits.Containers.Program
import Sudoku.Offset.RefinedRawBudget
import Sudoku.Offset.RefinedRawInterface

/-! Compile an executing binary schedule into a raw-query container generator.
The schedule enters its time bound through the number of enumerated targets. -/
namespace Sudoku.Frontier.RefinedRaw

open OAI.Algorithms.SubexponentialSAT BitProgram Filter
open OuterPreprocessingPorts (Data Word)

variable {l : ℕ}

def sourceBudget (ell : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (m n L LM LW : ℕ) : ℕ :=
  RawOuter.sourceBudget (ell n) (ContainerEntropy.degree n (ell n))
    (RawParameterStage.bound (RawUnary.timeBound T) n L) (L + RawUnary.timeBound T n L) m n L LM LW

def queryBound (ell : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  RefinedRawBudget.bound ell b (RawHeader.stageTime T b) (RawHeader.storage T b)

theorem source_correct (ell : ℕ → ℕ) (hsmall : ∀ n, ell n ≤ n + 1)
    (p : Program 8 22 l) (T : ℕ → ℕ → ℕ)
    (hp : RawUnary.BinarySpec p ell (fun n => ContainerEntropy.degree n (ell n)) T) {m N : ℕ}
    (edge : Fin m → Finset (Fin N)) (size masks retained : Word)
    (hsize : BinaryArithmetic.toNat size = N) (hlen : retained.length = m)
    (hwidth : ∀ i, (edge i).card ≤ 4) :
    ∃ final : Data, RawOuter.Result (ell N) (ContainerEntropy.degree N (ell N)) edge masks retained final ∧
      RunsIn (RawProgram.program p) (sourceBudget ell T m N size.length masks.length
        (OuterPreprocessingProgram.weighted edge).length)
        (initial (RawProgram.program p) (OuterPreprocessingProgram.input size masks
          (OuterPreprocessingProgram.weighted edge) retained)) (final.withPC none) := by
  have hu : RawParameterStage.Source (RawUnary.program p) ell
      (fun n => ContainerEntropy.degree n (ell n)) (RawUnary.timeBound T) :=
    RawUnary.source_correct p _ _ T hp hsmall
  exact RawOuter.source_correct (RawPrelude.correct (RawUnary.program p) rfl hu)
    edge size masks retained hsize hlen hwidth

theorem query_source (ell : ℕ → ℕ) (hsmall : ∀ n, ell n ≤ n + 1)
    (p : Program 8 22 l) (T : ℕ → ℕ → ℕ)
    (hp : RawUnary.BinarySpec p ell (fun n => ContainerEntropy.degree n (ell n)) T)
    (b : ℕ) (nb mask : Word) (hn : BinaryArithmetic.toNat nb = 4*b^4)
    (hnb : nb.length ≤ 4*b^4+1) (hm : mask.length = b^6) :
    ∃ final : Data, RawOuter.Result (ell (4*b^4)) (ContainerEntropy.degree (4*b^4) (ell (4*b^4)))
      (InputIndices.indexedEdge b) (Encoding.encodeList id (InputIndices.allRecords b)) mask final ∧
      RunsIn (RawProgram.program p) (queryBound ell T b)
        (initial (RawProgram.program p) (SudokuRecoveryInputProgram.context b nb ++ mask)) (final.withPC none) := by
  obtain ⟨final, hf, hr⟩ := source_correct ell hsmall p T hp (InputIndices.indexedEdge b) nb
    (Encoding.encodeList id (InputIndices.allRecords b)) mask hn hm
    (fun i => (InputIndices.indexedEdge_card b i).le)
  have h := RawHeader.padded T b nb.length hnb
  rw [SudokuRecoveryContextABI.context_append_mask]
  exact ⟨final, hf, hr.mono (RefinedRawBudget.sourceCost_le ell b nb hnb h.1 h.2)⟩

def ofBank (ell : ℕ → ℕ) (W : ℕ → ℝ) (hsmall : ∀ n, ell n ≤ n+1)
    (p : Program 8 22 l) (T : ℕ → ℕ → ℕ)
    (hp : RawUnary.BinarySpec p ell (fun n => ContainerEntropy.degree n (ell n)) T)
    (hpoly : ∃ C d : ℕ, ∀ n L, T n L ≤ C * (n+L+16)^d)
    (hW : ∀ᶠ b : ℕ in atTop, 0 ≤ W b)
    (hcount : DigitBatchRate.Majorized W (fun b =>
      (SubsetTargetProgram.targetCount (4*b^4) (4*ell (4*b^4)) : ℝ))) : Generator ell W where
  r := 40
  s := 160
  l := _
  program := RawProgram.program p
  bound := queryBound ell T
  growth := by
    obtain ⟨ht, hw⟩ := RawHeader.polynomial T hpoly
    exact RefinedRawBudget.eventually_bound ell hsmall hW ht hw hcount
  source := by
    intro b nb mask hv hl hm
    obtain ⟨f, hres, t, ht, hr⟩ := query_source ell hsmall p T hp b nb mask hv hl hm
    obtain ⟨ws, ho, hc, hw, heq⟩ := hres.records
    exact ⟨ws, t, f, hr, ho, ht, hw, heq, hc⟩

end Sudoku.Frontier.RefinedRaw

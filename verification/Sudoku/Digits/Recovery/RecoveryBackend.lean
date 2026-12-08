import Sudoku.SubexponentialSolver

/-! Restricted candidate queries for the fixed Sudoku decision program. -/

namespace Sudoku.Frontier.RecoveryBackend

open InputIndices OAI.Algorithms.SubexponentialSAT

abbrev Mask (b : ℕ) := Candidate b → Bool

/-- A completion compatible with both the clues and the controller's mask. -/
def Feasible {b : ℕ} (board : Board b) (m : Mask b) : Prop :=
  ∃ f : Completion b, IsSolution board f ∧ ∀ c, m (c, f c) = true

/-- Read the mask in native arithmetic order and turn off clue conflicts. -/
def wire {b : ℕ} (board : Board b) (m : Mask b) : List Bool :=
  List.ofFn fun i : Fin (b ^ 6) =>
    let e := (candidateEquiv b).symm i
    allowed board e && m e

@[simp] theorem wire_length {b : ℕ} (board : Board b) (m : Mask b) :
    (wire board m).length = b ^ 6 := by simp [wire]

/-- The semantic value whose evaluation by the native program is proved below. -/
noncomputable def answer {b : ℕ} (board : Board b) (m : Mask b) : Bool :=
  NativeSudokuDecision.answer b (wire board m)

private theorem mem_decode_wire {b : ℕ} (board : Board b) (m : Mask b) (i : Fin (b ^ 6)) :
    i ∈ FinMaskSelection.decode (b ^ 6) (wire board m) ↔
      Compatible board ((candidateEquiv b).symm i) ∧ m ((candidateEquiv b).symm i) = true := by
  have hi : i.val < (wire board m).length := by simp
  rw [FinMaskSelection.mem_decode, RecoveryProgramMask.mem_selected_at _ _ hi]
  simp [wire]

/-- A positive response means that a *single* Sudoku completion meets every
restriction in the query. This includes arbitrary (not necessarily cellwise)
subsets of the native candidate family. -/
theorem answer_correct {b : ℕ} (board : Board b) (m : Mask b) :
    answer board m = true ↔ Feasible board m := by
  rw [answer, NativeSudokuDecision.answer_eq_true]
  constructor
  · rintro ⟨chosen, hs, hn, hc⟩
    have hi : IsIndexedSmallCover board chosen := ⟨fun i h =>
      (mem_initialAvailable board i).mpr ((mem_decode_wire board m i).mp (hs h)).1, hc, hn⟩
    let raw := chosen.image (candidateEquiv b).symm
    have he : IsExactCover board raw := SetCoverReduction.isExactCover_of_smallCover board raw
      ((indexedSmallCover_iff board chosen).mp hi)
    let f := completionOfCover board raw he
    refine ⟨f, completionOfCover_isSolution board raw he, ?_⟩
    intro c
    have hmem : (c, f c) ∈ candidateSet f := (mem_candidateSet f _).mpr rfl
    rw [show candidateSet f = raw from candidateSet_completionOfCover board raw he] at hmem
    obtain ⟨i, hi, hpair⟩ := Finset.mem_image.mp hmem
    rw [← hpair]
    exact ((mem_decode_wire board m i).mp (hs hi)).2
  · rintro ⟨f, hf, hm⟩
    let chosen := (candidateSet f).image (candidateEquiv b)
    have hsmall := (SetCoverReduction.isExactCover_iff_smallCover board _).mp
      ((candidateSet_isExactCover_iff board f).mpr hf)
    have hi : IsIndexedSmallCover board chosen := (indexedSmallCover_iff board chosen).mpr (by
      simpa [chosen, Finset.image_image, Function.comp_def] using hsmall)
    refine ⟨chosen, ?_, hi.2.2, hi.2.1⟩
    intro i h
    have hallowed := (mem_initialAvailable board i).mp (hi.1 h)
    obtain ⟨⟨c, s⟩, hmem, rfl⟩ := Finset.mem_image.mp h
    have hs : f c = s := (mem_candidateSet f _).mp hmem
    apply (mem_decode_wire board m _).mpr
    exact ⟨hallowed, by simpa [← hs] using hm c⟩

/-- Little-endian binary header produced by repeated increments. Its input is
`4 b⁴`, so this simple construction costs only polynomial overhead. -/
def binaryHeader : ℕ → List Bool
  | 0 => []
  | n + 1 => BinaryArithmetic.carryAdd true (binaryHeader n)

private theorem binaryHeader_spec (n : ℕ) :
    BinaryArithmetic.toNat (binaryHeader n) = n ∧ (binaryHeader n).length ≤ n := by
  induction n with
  | zero => simp [binaryHeader]
  | succ n ih =>
    constructor
    · simp [binaryHeader, BinaryArithmetic.toNat_carryAdd, ih.1]
    · exact (BinaryArithmetic.length_carryAdd true _).trans (Nat.succ_le_succ ih.2)

/-- One fixed native instruction table realizes every restricted query,
with the same closed subexponential source-time bound for every board and mask. -/
theorem exists_uniform_backend :
    ∃ (r s l : ℕ) (p : BitProgram.Program r s l) (T : ℕ → ℕ),
      RecoveryProgramRuntime.LogSubexponential T ∧
      ∀ (b : ℕ) (board : Board b) (m : Mask b),
        ∃ (t : ℕ) (final : StructuredProgram.State r s),
          BitProgram.Trace p t (BitProgram.initial p
            (SudokuRecoveryInputProgram.context b (binaryHeader (4 * b ^ 4)) ++ wire board m))
            (final.withPC none) ∧ t ≤ T b ∧
            (final.stacks p.outputStack).head? = some (answer board m) := by
  obtain ⟨r, s, l, p, T, _, hT, htrace⟩ := SubexponentialSolver.exists_uniform_decision_backend
  refine ⟨r, s, l, p, T, hT, ?_⟩
  intro b board m
  obtain ⟨hv, hw⟩ := binaryHeader_spec (4 * b ^ 4)
  exact htrace b _ hv (hw.trans (Nat.le_succ _)) _ (wire_length board m)

/-- Execute actual native instructions until halt. Keep an explicit count of
source steps, independently of the witness bound used to prove termination. -/
def runToHalt {r s l : ℕ} (p : BitProgram.Program r s l)
    (a : BitProgram.Cfg r s l) (spent : ℕ) : Option (ℕ × BitProgram.Cfg r s l) :=
  match BitProgram.step p a with
  | none => some (spent, a)
  | some next => runToHalt p next (spent + 1)
partial_fixpoint

theorem runToHalt_of_trace {r s l t : ℕ} {p : BitProgram.Program r s l}
    {a z : BitProgram.Cfg r s l} (ht : BitProgram.Trace p t a z)
    (hz : BitProgram.step p z = none) (spent : ℕ) :
    runToHalt p a spent = some (spent + t, z) := by
  induction ht generalizing spent with
  | refl a => rw [runToHalt.eq_def, hz]; rfl
  | cons hs _ ih =>
    rw [runToHalt.eq_def, hs]
    simpa only [Nat.add_assoc, Nat.add_comm 1 _] using ih hz (spent + 1)

/-- No decision oracle or externally supplied fuel is used by this interpreter.
The executing instruction table and the adaptive mask fully determine its result. -/
def runQuery {r s l b : ℕ} (p : BitProgram.Program r s l) (board : Board b) (m : Mask b) :
    Option (ℕ × Bool) := do
  let (t, final) ← runToHalt p (BitProgram.initial p
    (SudokuRecoveryInputProgram.context b (binaryHeader (4 * b ^ 4)) ++ wire board m)) 0
  let v ← (final.stacks p.outputStack).head?
  return (t, v)

theorem runQuery_of_trace {r s l b : ℕ} (p : BitProgram.Program r s l) (board : Board b)
    (m : Mask b) {t : ℕ} {final : StructuredProgram.State r s} {bit : Bool}
    (ht : BitProgram.Trace p t (BitProgram.initial p
      (SudokuRecoveryInputProgram.context b (binaryHeader (4 * b ^ 4)) ++ wire board m))
      (final.withPC none)) (ho : (final.stacks p.outputStack).head? = some bit) :
    runQuery p board m = some (t, bit) := by
  have hrun := runToHalt_of_trace ht (BitProgram.step_none p _ rfl) 0
  simp [runQuery, hrun, ho, StructuredProgram.State.withPC]

/-- Boolean interface for a solver's adaptive controller. The native program
provided by `exists_executable_backend` returns a bit on *every* mask. -/
def query {r s l b : ℕ} (p : BitProgram.Program r s l) (board : Board b) (m : Mask b) : Bool :=
  ((runQuery p board m).map Prod.snd).getD false

theorem exists_executable_backend :
    ∃ (r s l : ℕ) (p : BitProgram.Program r s l) (T : ℕ → ℕ),
      RecoveryProgramRuntime.LogSubexponential T ∧
      ∀ (b : ℕ) (board : Board b) (m : Mask b),
        (∃ t ≤ T b, runQuery p board m = some (t, answer board m)) ∧
        (query p board m = true ↔ Feasible board m) := by
  obtain ⟨r, s, l, p, T, hT, run⟩ := exists_uniform_backend
  refine ⟨r, s, l, p, T, hT, ?_⟩
  intro b board m
  obtain ⟨t, final, ht, hn, ho⟩ := run b board m
  have h := runQuery_of_trace p board m ht ho
  exact ⟨⟨t, hn, h⟩, by simpa [query, h] using answer_correct board m⟩

end Sudoku.Frontier.RecoveryBackend

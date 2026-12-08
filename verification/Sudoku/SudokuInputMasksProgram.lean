import Sudoku.SudokuInputMaskLeaf
import Sudoku.SudokuCandidateIteratorSudoku

/-! The native mask leaf inside the actual six-coordinate iterator, with
exact candidate order and a uniform polynomial source-instruction budget. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SudokuCandidateIteratorProgram
open SudokuCandidateIteratorSudoku

/-- Invalid tuples are irrelevant to execution: the bounded iterator only
calls its leaf on valid coordinates. This is its total output specification. -/
def maskStep (b : ℕ) (values : Fin 6 → ℕ) (out : List Bool) : List Bool :=
  if h : ∀ i, values i < b then
    DPRecordEmitProgram.record (InputIndices.mask (toCandidate b values h)) ++ out
  else out

@[simp] theorem maskStep_valid (b : ℕ) (values : Fin 6 → ℕ)
    (h : ∀ i, values i < b) (out : List Bool) :
    maskStep b values out =
      DPRecordEmitProgram.record (InputIndices.mask (toCandidate b values h)) ++ out := by
  simp [maskStep, h]

private theorem context_outer {base d : Data} (hc : Context base d) (j : Fin 40)
    (hj : j.val ≤ 2 ∨ 15 ≤ j.val) (h1 : j ≠ 1) : d.stacks j = base.stacks j := by
  apply hc j h1
  · intro i h
    have hh := congrArg Fin.val h
    simp only [coordinate] at hh
    have := i.isLt
    omega
  · intro i h
    have hh := congrArg Fin.val h
    simp only [remaining] at hh
    have := i.isLt
    omega

/-- The callback contract is discharged by the native leaf execution, for
all loop-counter contents and all bounded coordinate values. -/
theorem maskLeaf_spec (b : ℕ) (base : Data)
    (hb : base.stacks 0 = unary b)
    (hwidth : base.stacks 38 = unary (4 * b ^ 4)) (h2 : base.stacks 2 = [])
    (hfree : ∀ j : Fin 40, 16 ≤ j.val → j.val ≤ 36 → base.stacks j = []) :
    LeafSpec maskLeaf (maskStep b) (fun _ => 2048 * (b + 1) ^ 4) base := by
  intro M values d hcontext hcoords _ hvalid
  have hv : ∀ j, values j < b := by simpa [hb, unary] using hvalid
  let candidate := toCandidate b values hv
  have hd0 : d.stacks 0 = unary b :=
    (context_outer hcontext 0 (Or.inl (by decide)) (by decide)).trans hb
  have hd38 : d.stacks 38 = unary (4 * b ^ 4) :=
    (context_outer hcontext 38 (Or.inr (by decide)) (by decide)).trans hwidth
  have hd2 : d.stacks 2 = [] :=
    (context_outer hcontext 2 (Or.inl (by decide)) (by decide)).trans h2
  have hdfree : ∀ j : Fin 40, 16 ≤ j.val → j.val ≤ 36 → d.stacks j = [] := by
    intro j hjlo hjhi
    exact (context_outer hcontext j (Or.inr (by omega)) (by intro h; subst j; omega)).trans
      (hfree j hjlo hjhi)
  obtain ⟨t, e, he, hs, ht⟩ := maskLeaf_eval candidate d hd0 hd38 hd2
    (hcoords 0) (hcoords 1) (hcoords 2) (hcoords 3) (hcoords 4) (hcoords 5) hdfree
  exact ⟨t, e, ht, he, by simpa [maskStep, hv, candidate] using hs⟩

/-- Prepending records in an increasing traversal reverses the record list,
while preserving every bit order within each record. -/
theorem fold_prepend_records (records acc : List (List Bool)) :
    records.foldl (fun out bits => DPRecordEmitProgram.record bits ++ out)
      (ProgramEncoding.encodeRecords acc) =
      ProgramEncoding.encodeRecords (records.reverse ++ acc) := by
  induction records generalizing acc with
  | nil => simp
  | cons bits records ih =>
      simp only [List.foldl_cons]
      change records.foldl (fun out bits => DPRecordEmitProgram.record bits ++ out)
        (ProgramEncoding.encodeRecords (bits :: acc)) = _
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact output order before the physical record-reversal pass. -/
theorem nested_maskStep (b : ℕ) :
    nestedWith (maskStep b) allCoordinates b (fun _ => 0) [false] =
      ProgramEncoding.encodeRecords ((InputIndices.allRecords b).reverse) := by
  rw [nestedWith_eq_candidate_fold b (maskStep b)
    (fun candidate out => DPRecordEmitProgram.record (InputIndices.mask candidate) ++ out)
    (fun values hv out => maskStep_valid b values hv out)]
  have h := fold_prepend_records (InputIndices.allRecords b) []
  rw [show ProgramEncoding.encodeRecords [] = [false] from rfl] at h
  simpa [InputIndices.allRecords, List.foldl_map] using h

theorem masksReady_free {b : ℕ} {board nBinary : List Bool} {d : Data}
    (hd : MasksReady b board nBinary d) :
    ∀ j : Fin 40, 16 ≤ j.val → j.val ≤ 36 → d.stacks j = [] := by
  intro j hjlo hjhi
  have hfree := hd.1.2.2.2.2.2.2 j
  rcases hfree with h | h | h | h | h | h | h | h
  · subst j; omega
  · subst j; omega
  · subst j; omega
  · subst j; exact hd.2.1
  · subst j; omega
  · subst j; omega
  · subst j; omega
  · exact h

/-- Actual source execution of all `b⁶` mask callbacks. Every stack other
than the record accumulator is restored, including board and loop workspace. -/
theorem sixMasks_eval (b : ℕ) (board nBinary : List Bool) (d : Data)
    (hd : MasksReady b board nBinary d) (hout : d.stacks 1 = [false]) :
    ∃ t e, Eval (sixCoordinates maskLeaf) t d e ∧
      e.stacks = Function.update d.stacks 1
        (ProgramEncoding.encodeRecords ((InputIndices.allRecords b).reverse)) ∧
      t ≤ 2186 * (b + 1) ^ 10 := by
  have hfree := masksReady_free hd
  obtain ⟨hready, h17, hwidth⟩ := hd
  obtain ⟨hb, _, _, _, hcoords, hrem, hstore⟩ := hready
  have h2 : d.stacks 2 = [] := by simpa using hstore 2
  have hmono : Monotone (fun _ : ℕ => 2048 * (b + 1) ^ 4) := fun _ _ _ => le_rfl
  have hspec := maskLeaf_spec b d hb hwidth h2 hfree
  obtain ⟨t, e, he, hs, ht⟩ := nest_eval_with maskLeaf (maskStep b)
    (fun _ => 2048 * (b + 1) ^ 4) hmono d hspec
    allCoordinates (by decide) b 0 (fun _ => 0) d (context_refl d)
    (by simp [hb, unary]) h2 (by simpa [unary] using hcoords)
    (by simp) (fun j _ => hrem j) (by simp)
    (by intro j hj; fin_cases j <;> simp [allCoordinates] at hj)
  have hbnd := withBudget_bound (fun _ => 2048 * (b + 1) ^ 4) hmono 6 b 0
  change t ≤ withBudget (fun _ => 2048 * (b + 1) ^ 4) 6 b 0 at ht
  have ht' : t ≤ (b + 1) ^ 6 * (2048 * (b + 1) ^ 4 + 138) := by
    simpa using ht.trans hbnd
  refine ⟨t, e, he, ?_, ?_⟩
  · simpa [hout, nested_maskStep] using hs
  · have hp : 1 ≤ (b + 1) ^ 4 := by
      have hpos : 0 < (b + 1) ^ 4 := by positivity
      omega
    have hpow : (b + 1) ^ 10 = (b + 1) ^ 6 * (b + 1) ^ 4 := by
      simpa using pow_add (b + 1) 6 4
    have hmul := Nat.mul_le_mul_left ((b + 1) ^ 6) hp
    rw [hpow]
    nlinarith

end Sudoku.SudokuInputPipelineProgram

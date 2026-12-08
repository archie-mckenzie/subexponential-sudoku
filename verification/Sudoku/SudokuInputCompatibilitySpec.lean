import Sudoku.SudokuInputCompatibilityLeaf
import Sudoku.SudokuInputQuerySudoku
import Sudoku.SudokuCandidateIteratorSudoku

/-! Uniform board semantics and the closed native compatibility-loop contract. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open InputIndices
open SubexpIndexWidthProgram (unary)
open SudokuInputQueryProgram (cluePrefix clueRest)

/-- An explicit polynomial source budget for one candidate's compatibility
query, including descriptor arithmetic and board copying/cleanup. -/
def compatibilityBudget (b : ℕ) : ℕ :=
  256 * (b + 1) ^ 4 + 2 * b +
    (8 * (b ^ 2 + 1) + 10) * b ^ 4 + 9 * (b ^ 2 + 1) +
    12 * (b ^ 2 + 2) + 9 * (b + 2 + (2 * b ^ 2 + 4) * b ^ 4) +
    3 * b ^ 2 + 100

private theorem encodeRecords_mapNat (codes : List ℕ) :
    ProgramEncoding.encodeRecords (codes.map Encoding.encodeNat) =
      Encoding.encodeList Encoding.encodeNat codes := by
  induction codes with
  | nil => rfl
  | cons c codes ih =>
    simpa [ProgramEncoding.encodeRecords, Encoding.encodeList] using
      congrArg (fun tail => true :: (Encoding.frame (Encoding.encodeNat c) ++ tail)) ih

theorem compatibilityLeaf_candidate_eval {b : ℕ} (board : Board b)
    (candidate : Candidate b) (d : Data)
    (hbase : d.stacks 0 = unary b) (hboard : d.stacks 15 = boardWire board)
    (hcoords : ∀ i : Fin 6,
      d.stacks (SudokuCandidateIteratorProgram.coordinate i) =
        unary (SudokuCandidateIteratorSudoku.candidateValues candidate i))
    (hwork : ∀ j ∈ compatibilityWork, d.stacks j = []) :
    ∃ t e, Eval compatibilityLeaf t d e ∧
      e.stacks = Function.update d.stacks 1 (allowed board candidate :: d.stacks 1) ∧
      t ≤ compatibilityBudget b := by
  let before := (cluePrefix board candidate).map Encoding.encodeNat
  let rest := (clueRest board candidate).map Encoding.encodeNat
  have hwire : before ++ Encoding.encodeNat (clueCode (board candidate.1)).val :: rest =
      (boardCodes board).map Encoding.encodeNat := by
    simpa only [before, rest, List.map_append, List.map_cons] using
      congrArg (List.map Encoding.encodeNat)
        (SudokuInputQueryProgram.clue_decomposition board candidate)
  have hboard' : d.stacks 15 = Encoding.encodeNat b ++ ProgramEncoding.encodeRecords
      (before ++ Encoding.encodeNat (clueCode (board candidate.1)).val :: rest) := by
    rw [hwire, encodeRecords_mapNat]
    exact hboard
  have hidx : pack4 b 0 candidate.1.1.1.val candidate.1.1.2.val
      candidate.1.2.1.val candidate.1.2.2.val = before.length := by
    rw [← cell_requirement_horner candidate]
    simp [before]
  have hsym : pack4 b 0 0 0 candidate.2.1.val candidate.2.2.val =
      (coordEquiv b candidate.2).val := by simp [pack4]; ring
  obtain ⟨t, e, he, hs, ht⟩ := compatibilityLeaf_eval b
    candidate.1.1.1.val candidate.1.1.2.val candidate.1.2.1.val candidate.1.2.2.val
    candidate.2.1.val candidate.2.2.val (clueCode (board candidate.1)).val
    (coordEquiv b candidate.2).val before rest d hbase
    (hcoords 0) (hcoords 1) (hcoords 2) (hcoords 3) (hcoords 4) (hcoords 5)
    hwork hboard' hidx hsym
  have hans : decide ((clueCode (board candidate.1)).val = 0 ∨
      (clueCode (board candidate.1)).val = (coordEquiv b candidate.2).val + 1) =
      allowed board candidate := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (allowed_iff_clueCodes board candidate).symm
  refine ⟨t, e, he, by simpa only [hans] using hs, ?_⟩
  have hcellcost := SudokuScopeArithmeticProgram.cost_le b 0
    candidate.1.1.1.val candidate.1.1.2.val candidate.1.2.1.val candidate.1.2.2.val
    (by decide) candidate.1.1.1.isLt.le candidate.1.1.2.isLt.le
    candidate.1.2.1.isLt.le candidate.1.2.2.isLt.le
  have hsymcost := SudokuScopeArithmeticProgram.cost_le b 0 0 0
    candidate.2.1.val candidate.2.2.val (by decide) (Nat.zero_le _) (Nat.zero_le _)
    candidate.2.1.isLt.le candidate.2.2.isLt.le
  have hp0 := SudokuInputQueryProgram.prefixCost_le (cluePrefix board candidate) (b ^ 2)
    (fun a ha => boardCodes_bound board a (List.mem_of_mem_take ha))
  have hpLen : (cluePrefix board candidate).length ≤ b ^ 4 := by
    simp only [SudokuInputQueryProgram.cluePrefix_length]
    exact (cellEquiv b candidate.1).isLt.le
  have hp := hp0.trans (Nat.mul_le_mul_left (8 * (b ^ 2 + 1) + 10) hpLen)
  have hc : (clueCode (board candidate.1)).val ≤ b ^ 2 := by
    have h := (clueCode (board candidate.1)).isLt
    omega
  have hsymbol : (coordEquiv b candidate.2).val + 1 ≤ b ^ 2 :=
    (coordEquiv b candidate.2).isLt
  have hmax : max ((clueCode (board candidate.1)).val + 1)
      ((coordEquiv b candidate.2).val + 2) ≤ b ^ 2 + 1 := by omega
  have hwireLen := boardWire_length_le board
  rw [hboard] at ht
  unfold compatibilityBudget
  change GreedyIndexLookupProgram.prefixCost before ≤ _ at hp
  omega

/-- The mathematical step is only a specification; native code computes its
value through coordinate arithmetic and the framed board parser. -/
def compatibilityStep {b : ℕ} (board : Board b) (values : Fin 6 → ℕ)
    (out : List Bool) : List Bool :=
  if h : ∀ i, values i < b then
    allowed board (SudokuCandidateIteratorSudoku.toCandidate b values h) :: out
  else out

/-- The actual fixed leaf closes the callback obligation of the six native
coordinate loops. No supplied trace or supplied SAT/clue answer remains. -/
theorem compatibilityLeaf_spec {b : ℕ} (board : Board b) (base : Data)
    (hbase : base.stacks 0 = unary b) (hboard : base.stacks 15 = boardWire board)
    (hwork : ∀ j ∈ compatibilityWork, base.stacks j = []) :
    SudokuCandidateIteratorProgram.LeafSpec compatibilityLeaf (compatibilityStep board)
      (fun _ => compatibilityBudget b) base := by
  intro M values d hc hv hM hvalid
  have hb : ∀ i, values i < b := by simpa [hbase, unary] using hvalid
  let candidate := SudokuCandidateIteratorSudoku.toCandidate b values hb
  have h0 : d.stacks 0 = base.stacks 0 := hc 0 (by decide)
    (fun i => (SudokuCandidateIteratorProgram.coordinate_ne_zero i).symm)
    (fun i => (SudokuCandidateIteratorProgram.remaining_ne_zero i).symm)
  have h15 : d.stacks 15 = base.stacks 15 := hc 15 (by decide)
    (by intro i; intro hi; have := congrArg Fin.val hi;
        simp [SudokuCandidateIteratorProgram.coordinate] at this; omega)
    (by intro i; intro hi; have := congrArg Fin.val hi;
        simp [SudokuCandidateIteratorProgram.remaining] at this; omega)
  have hw : ∀ j ∈ compatibilityWork, d.stacks j = [] := by
    intro j hj
    have hcoord : ∀ i, j ≠ SudokuCandidateIteratorProgram.coordinate i := by
      intro i hi
      have hjv : j.val = 2 ∨ 16 ≤ j.val := by
        simp only [compatibilityWork, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hh := congrArg Fin.val hi
      simp only [SudokuCandidateIteratorProgram.coordinate] at hh
      omega
    have hrem : ∀ i, j ≠ SudokuCandidateIteratorProgram.remaining i := by
      intro i hi
      have hjv : j.val = 2 ∨ 16 ≤ j.val := by
        simp only [compatibilityWork, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hh := congrArg Fin.val hi
      simp only [SudokuCandidateIteratorProgram.remaining] at hh
      omega
    have hne : j ≠ 1 := by
      intro heq; subst j; simp [compatibilityWork] at hj
    exact (hc j hne hcoord hrem).trans (hwork j hj)
  obtain ⟨t, e, he, hs, ht⟩ := compatibilityLeaf_candidate_eval board candidate d
    (h0.trans hbase) (h15.trans hboard)
    (by simpa [candidate, unary, SudokuCandidateIteratorProgram.unary] using hv) hw
  exact ⟨t, e, ht, he, by simpa only [compatibilityStep, dif_pos hb] using hs⟩

private theorem foldl_prepend {α β : Type*} (xs : List α) (f : α → β) (out : List β) :
    xs.foldl (fun acc x => f x :: acc) out = (xs.map f).reverse ++ out := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih => simp [ih, List.reverse_cons, List.append_assoc]

/-- Candidate order in the loop is the same arithmetic rank order as the
static family. An actual final transfer reverses this accumulated bit word. -/
theorem compatibility_fold {b : ℕ} (board : Board b) :
    SudokuCandidateIteratorProgram.nestedWith (compatibilityStep board)
      SudokuCandidateIteratorProgram.allCoordinates b (fun _ => 0) [] =
      (compatibilityMask board).reverse := by
  rw [SudokuCandidateIteratorSudoku.nestedWith_eq_candidate_fold b
    (compatibilityStep board) (fun e out => allowed board e :: out)
    (by intro values hv out; simp only [compatibilityStep, dif_pos hv])]
  simpa [compatibilityMask] using foldl_prepend (allCandidates b) (allowed board) []


theorem compatibilityReady_work {b : ℕ} {board nBinary masks : List Bool} {d : Data}
    (hd : CompatibilityReady b board nBinary masks d) :
    ∀ j ∈ compatibilityWork, d.stacks j = [] := by
  intro j hj
  have hstore := hd.1.2.2.2.2.2.2 j
  simp only [compatibilityWork, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa using hstore

/-- The complete compatibility pass executes exactly one native candidate
query per global rank and restores every non-accumulator stack. -/
theorem sixCompatibility_eval {b : ℕ} (board : Board b) (nBinary masks : List Bool)
    (d : Data) (hd : CompatibilityReady b (boardWire board) nBinary masks d)
    (hout : d.stacks 1 = []) :
    ∃ t e, Eval (SudokuCandidateIteratorProgram.sixCoordinates compatibilityLeaf) t d e ∧
      e.stacks = Function.update d.stacks 1 (compatibilityMask board).reverse ∧
      t ≤ (b + 1) ^ 6 * (compatibilityBudget b + 138) := by
  have hwork := compatibilityReady_work hd
  obtain ⟨hready, h17, h38, h39⟩ := hd
  obtain ⟨hb, hboard, hbinary, hbinaryValue, hcoords, hrem, hstore⟩ := hready
  have h2 : d.stacks 2 = [] := by simpa using hstore 2
  have hmono : Monotone (fun _ : ℕ => compatibilityBudget b) := fun _ _ _ => le_rfl
  have hspec := compatibilityLeaf_spec board d hb hboard hwork
  obtain ⟨t, e, he, hs, ht⟩ := SudokuCandidateIteratorProgram.nest_eval_with
    compatibilityLeaf (compatibilityStep board) (fun _ => compatibilityBudget b)
    hmono d hspec SudokuCandidateIteratorProgram.allCoordinates (by decide) b 0
    (fun _ => 0) d (SudokuCandidateIteratorProgram.context_refl d)
    (by simp [hb, unary]) h2 (by simpa [unary] using hcoords)
    (by simp) (fun j _ => hrem j) (by simp)
    (by intro j hj; fin_cases j <;> simp [SudokuCandidateIteratorProgram.allCoordinates] at hj)
  have hbnd := SudokuCandidateIteratorProgram.withBudget_bound
    (fun _ => compatibilityBudget b) hmono 6 b 0
  change t ≤ SudokuCandidateIteratorProgram.withBudget (fun _ => compatibilityBudget b) 6 b 0 at ht
  refine ⟨t, e, he, ?_, ?_⟩
  · simpa [hout, compatibility_fold] using hs
  · simpa using ht.trans hbnd

end Sudoku.SudokuInputPipelineProgram

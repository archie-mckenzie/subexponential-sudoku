import Sudoku.SudokuInputPipelineArithmetic
import Sudoku.SudokuInputPipelineQueryCall

/-! Native coordinate arithmetic, preserving board lookup, and compatibility
bit emission composed into the actual second-pass leaf of the frontend. -/

namespace Sudoku.SudokuInputPipelineProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls SubexpScanPrimitives
open SubexpIndexWidthProgram (unary)

def compatibilityWork : List (Fin 40) :=
  [2, 16, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]

private theorem replicate_true_sentinel (n : ℕ) :
    List.replicate n true ++ [true, false] =
      true :: (List.replicate n true ++ [false]) := by
  have h := congrArg (fun xs : List Bool => xs ++ [false])
    (List.replicate_succ' (n := n) (a := true)).symm
  simpa only [List.append_assoc, List.cons_append, List.nil_append,
    List.replicate_succ] using h

/-- The board decomposition identifies which clue occupies this computed
cell index. Its Boolean answer is computed by native code, never supplied as
a premise. Public outputs on stacks 17, 37, 38 and 39 are all framed. -/
theorem compatibilityLeaf_eval (b r₀ r₁ c₀ c₁ s₀ s₁ clue symbol : ℕ)
    (before rest : List (List Bool)) (d : Data)
    (hbase : d.stacks 0 = unary b)
    (h3 : d.stacks 3 = unary r₀) (h4 : d.stacks 4 = unary r₁)
    (h5 : d.stacks 5 = unary c₀) (h6 : d.stacks 6 = unary c₁)
    (h7 : d.stacks 7 = unary s₀) (h8 : d.stacks 8 = unary s₁)
    (hwork : ∀ j ∈ compatibilityWork, d.stacks j = [])
    (hboard : d.stacks 15 = Encoding.encodeNat b ++ ProgramEncoding.encodeRecords
      (before ++ Encoding.encodeNat clue :: rest))
    (hindex : InputIndices.pack4 b 0 r₀ r₁ c₀ c₁ = before.length)
    (hsymbol : InputIndices.pack4 b 0 0 0 s₀ s₁ = symbol) :
    ∃ t e, Eval compatibilityLeaf t d e ∧
      e.stacks = Function.update d.stacks 1
        (decide (clue = 0 ∨ clue = symbol + 1) :: d.stacks 1) ∧
      t ≤ SudokuScopeArithmeticProgram.cost b 0 r₀ r₁ c₀ c₁ +
        SudokuScopeArithmeticProgram.cost b 0 0 0 s₀ s₁ +
        2 * b + GreedyIndexLookupProgram.prefixCost before + 9 * (clue + 1) +
        12 * (max (clue + 1) (symbol + 2) + 1) +
        9 * (d.stacks 15).length + 3 * (symbol + 1) + 100 := by
  have hz (j : Fin 40) (hj : j ∈ compatibilityWork) := hwork j hj
  obtain ⟨ta, a, ha, hsa, hra, hta⟩ := pack_eval 26 0 b ![3, 4, 5, 6]
    ![r₀, r₁, c₀, c₁] d (by decide) (hz 26 (by decide)) hbase
    (hz 34 (by decide)) (hz 35 (by decide)) (hz 36 (by decide))
    (by intro i; fin_cases i <;> assumption)
  have hsa' : a.stacks = Function.update d.stacks 26 (unary before.length) := by
    simpa [hindex] using hsa
  obtain ⟨tb, f, hb, hsf, hrf, htb⟩ := pack_eval 27 0 b ![2, 29, 7, 8]
    ![0, 0, s₀, s₁] a (by decide)
    (by simpa [hsa'] using hz 27 (by decide)) (by simpa [hsa'] using hbase)
    (by simpa [hsa'] using hz 34 (by decide))
    (by simpa [hsa'] using hz 35 (by decide))
    (by simpa [hsa'] using hz 36 (by decide))
    (by
      intro i
      fin_cases i
      · simpa [hsa', unary] using hz 2 (by decide)
      · simpa [hsa', unary] using hz 29 (by decide)
      · simpa [hsa'] using h7
      · simpa [hsa'] using h8)
  have hsf' : f.stacks = Function.update
      (Function.update d.stacks 26 (unary before.length)) 27 (unary symbol) := by
    simpa [hsa', hsymbol] using hsf
  let g := pushed 27 true f
  let h := pushed 16 false g
  let next := afterTransfer h 27 16 0 1
  have hg : Eval (push 27 true) 2 f g := push_eval 27 true f
  have hh : Eval (push 16 false) 2 g h := push_eval 16 false g
  have htrans := transfer_eval h 27 16 0 1 (by decide) (by decide)
  have hlen : (h.stacks 27).length = symbol + 1 := by
    simp [h, g, pushed, hsf', unary]
  have hnext : next.stacks = Function.update
      (Function.update d.stacks 26 (unary before.length)) 16
        (Encoding.encodeNat (symbol + 1)) := by
    funext j
    by_cases hj16 : j = 16
    · subst j
      simp [next, afterTransfer, StackRoutines.transferStacks, h, g, pushed,
        hsf', hz 16 (by decide), Encoding.encodeNat, unary,
        List.replicate_succ, List.reverse_cons, List.append_assoc,
        List.replicate_succ', replicate_true_sentinel]
    by_cases hj27 : j = 27
    · subst j
      simp [next, afterTransfer, StackRoutines.transferStacks, hz 27 (by decide)]
    · simp [next, afterTransfer, StackRoutines.transferStacks, h, g, pushed,
        hsf', hj16, hj27]
  let ready := RegisterResetProgram.zeroed next
  have hreset : Eval RegisterResetProgram.all 8 next ready :=
    RegisterResetProgram.all_eval next
  obtain ⟨tq, q, hq, hsq, htq⟩ := clueQuery_eval b before rest clue symbol
    (unary before.length) (by simp [unary]) ready rfl
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hz 30 (by decide))
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hz 31 (by decide))
    (by simp [ready, RegisterResetProgram.zeroed, hnext])
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hz 32 (by decide))
    (by simp [ready, RegisterResetProgram.zeroed, hnext])
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hz 28 (by decide))
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hboard)
    (by simpa [ready, RegisterResetProgram.zeroed, hnext] using hz 33 (by decide))
  let answer := decide (clue = 0 ∨ clue = symbol + 1)
  have hsq' : q.stacks = Function.update d.stacks 28 [answer] := by
    rw [hsq]
    funext j
    by_cases hj26 : j = 26
    · subst j
      simp [ready, RegisterResetProgram.zeroed, hnext, hz 26 (by decide)]
    by_cases hj16 : j = 16
    · subst j
      simp [ready, RegisterResetProgram.zeroed, hnext, hz 16 (by decide)]
    · simp [ready, RegisterResetProgram.zeroed, hnext,
        Function.update_apply, hj26, hj16, answer]
  let popAnswer := (StructuredProgram.Atom.pop (28 : Fin 40) (7 : Fin 8) 6).eval q
  let finish := (StructuredProgram.Atom.push (1 : Fin 40) (7 : Fin 8)).eval popAnswer
  have hpop : Eval (atom (.pop 28 7 6)) 1 q popAnswer := .base (.atom _ _)
  have hpush : Eval (atom (.push 1 7)) 1 popAnswer finish := .base (.atom _ _)
  have hend : finish.stacks = Function.update d.stacks 1 (answer :: d.stacks 1) := by
    funext j
    by_cases hj1 : j = 1
    · subst j
      simp [finish, popAnswer, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
        readRegs, hsq']
    by_cases hj28 : j = 28
    · subst j
      simp [finish, popAnswer, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
        hsq', hz 28 (by decide)]
    · simp [finish, popAnswer, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
        hsq', hj1, hj28]
  have hall := ha.seq (hb.seq (hg.seq (hh.seq (htrans.seq
    (hreset.seq (hq.seq (hpop.seq (hpush.seq (.base (.skip finish))))))))))
  refine ⟨_, finish, hall, hend, ?_⟩
  rw [hlen]
  have hl15 : (ready.stacks 15).length = (d.stacks 15).length := by
    simp [ready, RegisterResetProgram.zeroed, hnext]
  rw [hl15] at htq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Nat.zero_mul, Nat.zero_add] at hta htb
  omega

end Sudoku.SudokuInputPipelineProgram

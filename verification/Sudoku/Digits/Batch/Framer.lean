import Sudoku.SATBatchController
import Sudoku.FramedWordEmitter
import OAI.Algorithms.SubexponentialSAT.ProgramEncoding

/-! The container stream encodes a list of reversed placement masks. This
transducer consumes the list markers and prepends each reversed frame to
the SAT controller's pending stack. It preserves every occurrence. -/

namespace Sudoku.Frontier.DigitBatchFramer

open OAI.Algorithms.SubexponentialSAT BitProgram

abbrev Word := List Bool

/-- The two loops start at labels zero (record tag) and four (frame tag).
Each data bit is pushed followed by its true marker. -/
def program : Program 2 2 10 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code := ![.pop 0 0 1 1, .branch 0 2 9, .set 0 false 3, .push 1 0 4,
            .pop 0 0 1 5, .branch 0 6 0, .pop 0 0 1 7, .push 1 0 8,
            .push 1 1 4, .halt]

def budget (ws : List Word) : ℕ :=
  5 * (ws.map List.length).sum + 6 * ws.length + 3

private def data (v p : Bool) (src dst : Word) : StructuredProgram.State 2 2 :=
  ⟨![v,p], ![src,dst]⟩

private abbrev cfg (q : Option (Fin 10)) (v p : Bool) (src dst : Word) : Cfg 2 2 10 :=
  (data v p src dst).withPC q

private theorem update_zero {α : Type} (x y z : α) :
    Function.update (![x, y] : Fin 2 → α) 0 z = ![z, y] := by
  funext i
  fin_cases i <;> rfl

private theorem update_one {α : Type} (x y z : α) :
    Function.update (![x, y] : Fin 2 → α) 1 z = ![x, z] := by
  funext i
  fin_cases i <;> rfl

local macro "instruction" : tactic => `(tactic|
  simp [cfg, data, StructuredProgram.State.withPC, step, program, execInstr, readRegs,
    update_zero, update_one])

private theorem frame_trace (bits tail acc : Word) (v p : Bool) :
    Trace program (5 * bits.length + 2)
      (cfg (some 4) v p (Encoding.frame bits ++ tail) acc)
      (cfg (some 0) false true tail (FramedWordEmitter.pairs bits.reverse ++ acc)) := by
  induction bits generalizing v p acc with
  | nil =>
    refine Computation.Trace.cons (b := cfg (some 5) false true tail acc) ?_
      (Computation.Trace.cons ?_ (.refl _))
    · instruction
    · simp only [List.reverse_nil, FramedWordEmitter.pairs, List.nil_append]
      instruction
  | cons bit bits ih =>
    let src := Encoding.frame bits ++ tail
    have head : Trace program 5 (cfg (some 4) v p (true :: bit :: src) acc)
        (cfg (some 4) bit true src (true :: bit :: acc)) := by
      refine Computation.Trace.cons (b := cfg (some 5) true true (bit :: src) acc) ?_
        (Computation.Trace.cons (b := cfg (some 6) true true (bit :: src) acc) ?_
        (Computation.Trace.cons (b := cfg (some 7) bit true src acc) ?_
        (Computation.Trace.cons (b := cfg (some 8) bit true src (bit :: acc)) ?_
        (Computation.Trace.cons ?_ (.refl _))))) <;> instruction
    have tr := head.trans (ih (true :: bit :: acc) bit true)
    have cost : 5 * (bit :: bits).length + 2 = 5 + (5 * bits.length + 2) := by
      simp only [List.length_cons]; omega
    rw [cost]
    simpa only [Encoding.frame_cons, List.cons_append, src, List.reverse_cons,
      FramedWordEmitter.pairs_append, FramedWordEmitter.pairs, List.append_assoc,
      List.cons_append, List.nil_append] using tr

private theorem list_trace (ws : List Word) (acc : Word) (v p : Bool) :
    Trace program (budget ws)
      (cfg (some 0) v p (ProgramEncoding.encodeRecords ws) acc)
      (cfg none false true []
        (SATBatchController.wireWords (ws.reverse.map List.reverse) ++ acc)) := by
  induction ws generalizing acc v p with
  | nil =>
    change Trace program 3 (cfg (some 0) v p [false] acc)
      (cfg none false true [] ([] ++ acc))
    refine Computation.Trace.cons (b := cfg (some 1) false true [] acc) ?_
      (Computation.Trace.cons (b := cfg (some 9) false true [] acc) ?_
      (Computation.Trace.cons ?_ (.refl _))) <;> instruction
  | cons bits ws ih =>
    let tail := ProgramEncoding.encodeRecords ws
    let frame := Encoding.frame bits ++ tail
    have head : Trace program 4 (cfg (some 0) v p (true :: frame) acc)
        (cfg (some 4) false true frame (false :: acc)) := by
      refine Computation.Trace.cons (b := cfg (some 1) true true frame acc) ?_
        (Computation.Trace.cons (b := cfg (some 2) true true frame acc) ?_
        (Computation.Trace.cons (b := cfg (some 3) false true frame acc) ?_
        (Computation.Trace.cons ?_ (.refl _)))) <;> instruction
    have tr := (head.trans (frame_trace bits tail (false :: acc) false true)).trans
      (ih (FramedWordEmitter.pairs bits.reverse ++ false :: acc) false true)
    have cost : budget (bits :: ws) = 4 + (5 * bits.length + 2) + budget ws := by
      simp [budget, Nat.mul_add]; omega
    rw [cost]
    change Trace program _ (cfg (some 0) v p (true :: frame) acc) _
    simpa [SATBatchController.wireWords, List.reverse_cons, List.flatMap_append,
      FramedWordEmitter.wire_eq_pairs, List.append_assoc] using tr

/-- Physical source trace on the original container list. The output contains
the forward masks, in reverse container order. -/
theorem source_trace (ws : List Word) :
    ∃ final : StructuredProgram.State 2 2,
      Trace program (budget ws) (initial program (ProgramEncoding.encodeRecords ws))
        (final.withPC none) ∧
      final.stacks program.outputStack = SATBatchController.wireWords (ws.reverse.map List.reverse) := by
  let out := SATBatchController.wireWords (ws.reverse.map List.reverse)
  refine ⟨data false true [] out, ?_, rfl⟩
  have start : initial program (ProgramEncoding.encodeRecords ws) =
      cfg (some 0) false false (ProgramEncoding.encodeRecords ws) [] := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  rw [start]
  simpa only [List.append_nil, out] using list_trace ws [] false false

theorem budget_uniform (ws : List Word) (n : ℕ) (h : ∀ w ∈ ws, w.length = n) :
    budget ws = (5*n + 6) * ws.length + 3 := by
  have hs : (ws.map List.length).sum = n * ws.length := by
    induction ws with
    | nil => simp
    | cons a as ih =>
      have hl := h a List.mem_cons_self
      have hr := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      simp [hl, hr, Nat.mul_add, Nat.add_comm]
  rw [budget, hs]
  ring

end Sudoku.Frontier.DigitBatchFramer

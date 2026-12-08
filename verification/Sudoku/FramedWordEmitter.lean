import Sudoku.FramedWordParser

/-!
# A measured emitter for framed Boolean words

The fixed instruction table consumes the source word, reverses it into an
empty temporary stack, and emits its framed representation before the
destination's existing suffix. Its specification is an actual source trace.
-/

namespace Sudoku.FramedWordEmitter

open OAI.Algorithms.SubexponentialSAT
open BitProgram StackRoutines

def pairs : List Bool → List Bool
  | [] => []
  | bit :: rest => true :: bit :: pairs rest

@[simp] theorem pairs_append (left right : List Bool) :
    pairs (left ++ right) = pairs left ++ pairs right := by
  induction left with
  | nil => rfl
  | cons bit rest ih => simp only [List.cons_append, pairs, ih]

theorem wire_eq_pairs (word : List Bool) : FramedWordParser.wire word = pairs word ++ [false] := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [FramedWordParser.wire, pairs, List.cons_append, ih]

variable {r s : ℕ}

/-- Reverse the raw payload, emit its final `false`, and then emit one
payload/marker pair per reversed bit. The table is independent of the word. -/
def program (src tmp dst : Fin s) (value present : Fin r) : Program r s 9 where
  inputStack := src
  outputStack := dst
  entry := 0
  code := ![.pop src value present 1, .branch present 2 3,
    .push tmp value 0, .push dst present 4,
    .pop tmp value present 5, .branch present 6 8,
    .push dst value 7, .push dst present 4, .halt]

def encodeStacks (tmp dst : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) : Fin s → List Bool :=
  Function.update (Function.update stk tmp []) dst (pairs word.reverse ++ stk dst)

def encodeResult (tmp dst : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Fin s → List Bool) (word : List Bool) : Cfg r s 9 :=
  ⟨some 8, readRegs regs value present none, encodeStacks tmp dst stk word⟩

/-- Every payload bit takes one pop, one branch, and two pushes. -/
theorem encode_trace (src tmp dst : Fin s) (value present : Fin r)
    (htd : tmp ≠ dst) (hvp : value ≠ present)
    (word : List Bool) (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk tmp = word) :
    Trace (program src tmp dst value present) (4 * word.length + 2)
      ⟨some 4, regs, stk⟩ (encodeResult tmp dst value present regs stk word) := by
  induction word generalizing regs stk with
  | nil =>
    have hstacks : encodeStacks tmp dst stk [] = Function.update stk tmp [] := by
      funext j
      by_cases hj : j = dst
      · subst j; simp [encodeStacks, pairs, htd.symm]
      · simp [encodeStacks, hj]
    refine Computation.Trace.cons
      (b := ⟨some 5, readRegs regs value present none, Function.update stk tmp []⟩)
      ?_ (Computation.Trace.cons ?_ (Computation.Trace.refl _))
    · simp [step, program, execInstr, hinput]
    · simp [step, program, execInstr, encodeResult, hstacks, readRegs]
  | cons bit word ih =>
    let regs' := readRegs regs value present (some bit)
    let stk' := Function.update (Function.update stk tmp word) dst (true :: bit :: stk dst)
    have hinput' : stk' tmp = word := by simp [stk', htd]
    have hrec := ih regs' stk' hinput'
    have hfinish : encodeResult tmp dst value present regs' stk' word =
        encodeResult tmp dst value present regs stk (bit :: word) := by
      have hr : readRegs regs' value present none = readRegs regs value present none :=
        FramedWordParser.readRegs_overwrite regs value present _ _
      have hs : encodeStacks tmp dst stk' word = encodeStacks tmp dst stk (bit :: word) := by
        funext j
        by_cases hj : j = dst
        · subst j
          simp [encodeStacks, stk', List.reverse_cons, pairs_append, pairs, List.append_assoc]
        · by_cases hk : j = tmp
          · subst j; simp [encodeStacks, htd]
          · simp [encodeStacks, stk', hj, hk]
      simp only [encodeResult, hr, hs]
    rw [hfinish] at hrec
    have ht : Trace (program src tmp dst value present) (4 * word.length + 2 + 1 + 1 + 1 + 1)
        ⟨some 4, regs, stk⟩ (encodeResult tmp dst value present regs stk (bit :: word)) := by
      refine Computation.Trace.cons
        (b := ⟨some 5, regs', Function.update stk tmp word⟩) ?_ ?_
      · simp [step, program, execInstr, hinput, regs']
      · refine Computation.Trace.cons
          (b := ⟨some 6, regs', Function.update stk tmp word⟩) ?_ ?_
        · simp [step, program, execInstr, regs', readRegs]
        · refine Computation.Trace.cons
            (b := ⟨some 7, regs',
              Function.update (Function.update stk tmp word) dst (bit :: stk dst)⟩) ?_ ?_
          · simp [step, program, execInstr, regs', readRegs, hvp, htd.symm]
          · refine Computation.Trace.cons ?_ hrec
            simp [step, program, execInstr, regs', stk', readRegs]
    simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using ht

def emittedStacks (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) : Fin s → List Bool :=
  Function.update (Function.update (Function.update stk src []) tmp []) dst
    (FramedWordParser.wire word ++ stk dst)

def result (src tmp dst : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Fin s → List Bool) (word : List Bool) : Cfg r s 9 :=
  ⟨none, readRegs regs value present none, emittedStacks src tmp dst stk word⟩

/-- Complete execution, including reversal, delimiter generation, encoding
and the terminating halt. Existing destination data is retained as a suffix. -/
theorem program_trace (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (word : List Bool) (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk src = word) (htmp : stk tmp = []) :
    Trace (program src tmp dst value present) (7 * word.length + 6)
      ⟨some 0, regs, stk⟩ (result src tmp dst value present regs stk word) := by
  let reversed := transferStacks src tmp stk
  let marked := Function.update reversed dst (false :: reversed dst)
  let regs' := readRegs regs value present none
  have hr := transfer_trace (program src tmp dst value present) src tmp value present
    0 1 2 3 hst hvp rfl rfl rfl regs stk
  have hm : Trace (program src tmp dst value present) 1
      (transferResult 3 src tmp value present regs stk)
      ⟨some 4, regs', marked⟩ := by
    refine Computation.Trace.cons ?_ (Computation.Trace.refl _)
    simp [step, program, execInstr, transferResult, regs', marked, reversed, readRegs]
  have hmarked : marked tmp = word.reverse := by
    simp [marked, reversed, transferStacks, htd, hinput, htmp]
  have he := encode_trace src tmp dst value present htd hvp word.reverse regs' marked hmarked
  have hstacks : encodeStacks tmp dst marked word.reverse = emittedStacks src tmp dst stk word := by
    funext j
    by_cases hj : j = dst
    · subst j
      simp [encodeStacks, emittedStacks, marked, reversed, transferStacks,
        htd.symm, hsd.symm, wire_eq_pairs, List.append_assoc]
    · by_cases hk : j = tmp
      · subst j; simp [encodeStacks, emittedStacks, htd]
      · by_cases hl : j = src
        · subst j; simp [encodeStacks, emittedStacks, marked, reversed, transferStacks, hst, hsd]
        · simp [encodeStacks, emittedStacks, marked, reversed, transferStacks, hj, hk, hl]
  have he' : Trace (program src tmp dst value present) (4 * word.length + 2)
      ⟨some 4, regs', marked⟩
      ⟨some 8, readRegs regs value present none, emittedStacks src tmp dst stk word⟩ := by
    simpa only [List.length_reverse, encodeResult, hstacks, regs',
      FramedWordParser.readRegs_overwrite] using he
  have hh : Trace (program src tmp dst value present) 1
      ⟨some 8, readRegs regs value present none, emittedStacks src tmp dst stk word⟩
      (result src tmp dst value present regs stk word) :=
    Computation.Trace.cons rfl (Computation.Trace.refl _)
  have ht := ((hr.trans hm).trans he').trans hh
  rw [hinput] at ht
  convert ht using 1 <;> omega

theorem call_eval (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (word : List Bool) (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk src = word) (htmp : stk tmp = []) :
    StructuredCalls.Eval (.call (program src tmp dst value present)) (7 * word.length + 6)
      ⟨regs, stk⟩ ⟨readRegs regs value present none, emittedStacks src tmp dst stk word⟩ := by
  exact StructuredCalls.Eval.call _
    (program_trace src tmp dst value present hst hsd htd hvp word regs stk hinput htmp)

theorem emitted_source (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) (hst : src ≠ tmp) (hsd : src ≠ dst) :
    emittedStacks src tmp dst stk word src = [] := by
  simp [emittedStacks, hst, hsd]

theorem emitted_temporary (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) (htd : tmp ≠ dst) :
    emittedStacks src tmp dst stk word tmp = [] := by
  simp [emittedStacks, htd]

theorem emitted_destination (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) : emittedStacks src tmp dst stk word dst =
      FramedWordParser.wire word ++ stk dst := by
  simp [emittedStacks]

theorem emitted_frame (src tmp dst j : Fin s) (stk : Fin s → List Bool)
    (word : List Bool) (hjs : j ≠ src) (hjt : j ≠ tmp) (hjd : j ≠ dst) :
    emittedStacks src tmp dst stk word j = stk j := by
  simp [emittedStacks, hjs, hjt, hjd]

end Sudoku.FramedWordEmitter

import OAI.Algorithms.SubexponentialSAT.StructuredCalls
import OAI.Algorithms.SubexponentialSAT.StackRoutines

/-!
# A measured parser for framed Boolean words

Each payload bit is preceded by `true`, and `false` terminates the record.
The fixed eight-label program consumes exactly one record, reverses its
temporary stack, and preserves every unrelated stack. Its cost theorem is
an actual finite instruction trace, not a charge assigned to a function.
-/

namespace Sudoku.FramedWordParser

open OAI.Algorithms.SubexponentialSAT
open BitProgram StackRoutines

def wire : List Bool → List Bool
  | [] => [false]
  | b :: rest => true :: b :: wire rest

@[simp] theorem wire_length (word : List Bool) : (wire word).length = 2 * word.length + 1 := by
  induction word with
  | nil => rfl
  | cons b rest ih => simp only [wire, List.length_cons, ih]; omega

theorem readRegs_overwrite {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (old new : Option Bool) :
    readRegs (readRegs regs value present old) value present new =
      readRegs regs value present new := by
  funext j
  by_cases hp : j = present
  · subst j; simp [readRegs]
  · by_cases hv : j = value
    · subst j; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

variable {r s : ℕ}

/-- Scan the frame into `tmp`, then transfer it to `dst` in the original
order. All ports are fixed finite data, independent of the input word. -/
def program (src tmp dst : Fin s) (value present : Fin r) : Program r s 8 where
  inputStack := src
  outputStack := dst
  entry := 0
  code := ![.pop src value present 1, .branch value 2 4,
    .pop src value present 3, .push tmp value 0,
    .pop tmp value present 5, .branch present 6 7,
    .push dst value 4, .halt]

def scanStacks (src tmp : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) : Fin s → List Bool :=
  Function.update (Function.update stk src tail) tmp (word.reverse ++ stk tmp)

def scanResult (src tmp : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Fin s → List Bool) (word tail : List Bool) : Cfg r s 8 :=
  ⟨some 4, readRegs regs value present (some false), scanStacks src tmp stk word tail⟩

/-- The scanner consumes markers as well as payload bits. -/
theorem scan_trace (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hvp : value ≠ present)
    (word tail : List Bool) (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk src = wire word ++ tail) :
    Trace (program src tmp dst value present) (4 * word.length + 2)
      ⟨some 0, regs, stk⟩ (scanResult src tmp value present regs stk word tail) := by
  induction word generalizing regs stk with
  | nil =>
    have hstacks : scanStacks src tmp stk [] tail = Function.update stk src tail := by
      funext j
      by_cases hj : j = tmp
      · subst j; simp [scanStacks, hst.symm]
      · simp [scanStacks, hj]
    refine Computation.Trace.cons
      (b := ⟨some 1, readRegs regs value present (some false), Function.update stk src tail⟩)
      ?_ (Computation.Trace.cons ?_ (Computation.Trace.refl _))
    · simp [step, program, execInstr, hinput, wire]
    · simp [step, program, execInstr, scanResult, hstacks, readRegs, hvp]
  | cons bit word ih =>
    let regs' := readRegs regs value present (some bit)
    let stk' := Function.update
      (Function.update stk src (wire word ++ tail)) tmp (bit :: stk tmp)
    have hinput' : stk' src = wire word ++ tail := by simp [stk', hst]
    have hrec := ih regs' stk' hinput'
    have hfinish : scanResult src tmp value present regs' stk' word tail =
        scanResult src tmp value present regs stk (bit :: word) tail := by
      have hr : readRegs regs' value present (some false) =
          readRegs regs value present (some false) := by
        exact readRegs_overwrite regs value present _ _
      have hs : scanStacks src tmp stk' word tail =
          scanStacks src tmp stk (bit :: word) tail := by
        funext j
        by_cases hj : j = tmp
        · subst j; simp [scanStacks, stk', List.reverse_cons, List.append_assoc]
        · by_cases hk : j = src
          · subst j; simp [scanStacks, hst]
          · simp [scanStacks, stk', hj, hk]
      simp only [scanResult, hr, hs]
    rw [hfinish] at hrec
    have ht : Trace (program src tmp dst value present) (4 * word.length + 2 + 1 + 1 + 1 + 1)
        ⟨some 0, regs, stk⟩ (scanResult src tmp value present regs stk (bit :: word) tail) := by
      refine Computation.Trace.cons
        (b := ⟨some 1, readRegs regs value present (some true),
          Function.update stk src (bit :: (wire word ++ tail))⟩) ?_ ?_
      · simp [step, program, execInstr, hinput, wire]
      · refine Computation.Trace.cons
          (b := ⟨some 2, readRegs regs value present (some true),
            Function.update stk src (bit :: (wire word ++ tail))⟩) ?_ ?_
        · simp [step, program, execInstr, readRegs, hvp]
        · refine Computation.Trace.cons
            (b := ⟨some 3, regs', Function.update stk src (wire word ++ tail)⟩) ?_ ?_
          · simp [step, program, execInstr, regs', readRegs_overwrite]
          · refine Computation.Trace.cons ?_ hrec
            simp [step, program, execInstr, regs', stk', readRegs, hvp, hst.symm]
    simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using ht

def parsedStacks (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) : Fin s → List Bool :=
  Function.update (Function.update (Function.update stk src tail) tmp []) dst
    (word ++ stk dst)

def result (src tmp dst : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Fin s → List Bool) (word tail : List Bool) : Cfg r s 8 :=
  ⟨none, readRegs regs value present none, parsedStacks src tmp dst stk word tail⟩

/-- Exact execution of the parser, including the terminating halt. -/
theorem program_trace (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst)
    (hvp : value ≠ present) (word tail : List Bool)
    (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk src = wire word ++ tail) (htmp : stk tmp = []) :
    Trace (program src tmp dst value present) (7 * word.length + 5)
      ⟨some 0, regs, stk⟩ (result src tmp dst value present regs stk word tail) := by
  have hs := scan_trace src tmp dst value present hst hvp word tail regs stk hinput
  let scanned := scanStacks src tmp stk word tail
  have hm := transfer_trace (program src tmp dst value present) tmp dst value present
    4 5 6 7 htd hvp rfl rfl rfl
    (readRegs regs value present (some false)) scanned
  have hlen : (scanned tmp).length = word.length := by simp [scanned, scanStacks, htmp]
  have hstacks : transferStacks tmp dst scanned = parsedStacks src tmp dst stk word tail := by
    funext j
    by_cases hj : j = dst
    · subst j
      simp [transferStacks, scanned, scanStacks, parsedStacks, htmp, htd.symm, hsd.symm]
    · by_cases hk : j = tmp
      · subst j; simp [transferStacks, parsedStacks, htd]
      · simp [transferStacks, scanned, scanStacks, parsedStacks, hj, hk]
  have hm' : Trace (program src tmp dst value present) (3 * word.length + 2)
      (scanResult src tmp value present regs stk word tail)
      ⟨some 7, readRegs regs value present none, parsedStacks src tmp dst stk word tail⟩ := by
    simpa only [hlen, transferResult, readRegs_overwrite, hstacks, scanResult] using hm
  have hh : Trace (program src tmp dst value present) 1
      ⟨some 7, readRegs regs value present none, parsedStacks src tmp dst stk word tail⟩
      (result src tmp dst value present regs stk word tail) := by
    exact Computation.Trace.cons rfl (Computation.Trace.refl _)
  have ht := (hs.trans hm').trans hh
  convert ht using 1 <;> omega

/-- Direct call interface for a structured caller. -/
theorem call_eval (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst)
    (hvp : value ≠ present) (word tail : List Bool)
    (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hinput : stk src = wire word ++ tail) (htmp : stk tmp = []) :
    StructuredCalls.Eval (.call (program src tmp dst value present)) (7 * word.length + 5)
      ⟨regs, stk⟩ ⟨readRegs regs value present none, parsedStacks src tmp dst stk word tail⟩ := by
  exact StructuredCalls.Eval.call _
    (program_trace src tmp dst value present hst hsd htd hvp word tail regs stk hinput htmp)

theorem parsed_source (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) (hst : src ≠ tmp) (hsd : src ≠ dst) :
    parsedStacks src tmp dst stk word tail src = tail := by
  simp [parsedStacks, hst, hsd]

theorem parsed_temporary (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) (htd : tmp ≠ dst) :
    parsedStacks src tmp dst stk word tail tmp = [] := by
  simp [parsedStacks, htd]

theorem parsed_destination (src tmp dst : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) : parsedStacks src tmp dst stk word tail dst = word ++ stk dst := by
  simp [parsedStacks]

theorem parsed_frame (src tmp dst j : Fin s) (stk : Fin s → List Bool)
    (word tail : List Bool) (hjs : j ≠ src) (hjt : j ≠ tmp) (hjd : j ≠ dst) :
    parsedStacks src tmp dst stk word tail j = stk j := by
  simp [parsedStacks, hjs, hjt, hjd]

end Sudoku.FramedWordParser

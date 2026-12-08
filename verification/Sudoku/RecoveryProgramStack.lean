import OAI.Algorithms.SubexponentialSAT.StackRoutines
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-!
# Paid construction of recovery queries

The query assembler uses three preserving copies, one reversal by transfer,
and two single-bit instructions. Its program is fixed before any query data
is supplied. The trace includes every copied bit, empty-stack test, and return.
-/

namespace Sudoku.RecoveryProgramStack

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {r s : ℕ}

def copy (src dst tmp : Fin s) (value present : Fin r) : Cmd r s :=
  .call (StackRoutines.copyProgram src dst tmp value present)

def copyState (src dst : Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none, StackRoutines.copyStacks src dst a.stacks⟩

theorem copy_eval (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (a : State r s) (htmp : a.stacks tmp = []) :
    Eval (copy src dst tmp value present) (7 * (a.stacks src).length + 5)
      a (copyState src dst value present a) := by
  have ht := StackRoutines.copyProgram_trace src dst tmp value present
    hsd hst htd hvp a.regs a.stacks htmp
  have hh := StackRoutines.halt_after_trace (StackRoutines.copyProgram src dst tmp value present)
    ht (7 : Fin 8) rfl rfl
  apply Eval.call
  simpa only [StackRoutines.copyResult, StructuredProgram.State.withPC,
    copyState, StackRoutines.copyProgram, Nat.add_assoc] using hh

def transfer (src dst : Fin s) (value present : Fin r) : Cmd r s :=
  .call (StackRoutines.transferProgram src dst value present)

def transferState (src dst : Fin s) (value present : Fin r) (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none, StackRoutines.transferStacks src dst a.stacks⟩

theorem transfer_eval (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present) (a : State r s) :
    Eval (transfer src dst value present) (3 * (a.stacks src).length + 3)
      a (transferState src dst value present a) := by
  have ht := StackRoutines.transferProgram_trace src dst value present
    hsd hvp a.regs a.stacks
  have hh := StackRoutines.halt_after_trace (StackRoutines.transferProgram src dst value present)
    ht (3 : Fin 4) rfl rfl
  apply Eval.call
  simpa only [StackRoutines.transferResult, StructuredProgram.State.withPC,
    transferState, StackRoutines.transferProgram, Nat.add_assoc] using hh

def pushFalse (dst : Fin s) (value : Fin r) : Cmd r s :=
  .base (.seq (.atom (.set value false)) (.atom (.push dst value)))

def pushFalseState (dst : Fin s) (value : Fin r) (a : State r s) : State r s :=
  ⟨Function.update a.regs value false, Function.update a.stacks dst (false :: a.stacks dst)⟩

theorem pushFalse_eval (dst : Fin s) (value : Fin r) (a : State r s) :
    Eval (pushFalse dst value) 2 a (pushFalseState dst value a) := by
  apply Eval.base
  convert (StructuredProgram.Eval.atom (.set value false) a).seq
    (StructuredProgram.Eval.atom (.push dst value) _) using 1 <;>
    simp [pushFalseState, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, BitProgram.execInstr]

/- The six ports are: immutable context, reversed completed prefix, unvisited
tail, query output, preserving-copy temporary, and reversal temporary. -/
def query (port : Fin 6 → Fin s) (value present : Fin r) : Cmd r s :=
  .seq (copy (port 2) (port 3) (port 4) value present)
    (.seq (pushFalse (port 3) value)
      (.seq (copy (port 1) (port 5) (port 4) value present)
        (.seq (transfer (port 5) (port 3) value present)
          (copy (port 0) (port 3) (port 4) value present))))

def queryState (port : Fin 6 → Fin s) (value present : Fin r)
    (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks (port 3)
      (a.stacks (port 0) ++ (a.stacks (port 1)).reverse ++ false :: a.stacks (port 2))⟩

def queryTime (port : Fin 6 → Fin s) (a : State r s) : ℕ :=
  7 * (a.stacks (port 0)).length + 10 * (a.stacks (port 1)).length +
    7 * (a.stacks (port 2)).length + 20

/-- Exact bit-instruction cost for constructing a tentative deletion query.
The original masks and context survive, and both temporary stacks are empty. -/
theorem query_eval (port : Fin 6 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hout : a.stacks (port 3) = []) (hcopy : a.stacks (port 4) = [])
    (hreverse : a.stacks (port 5) = []) :
    Eval (query port value present) (queryTime port a) a
      (queryState port value present a) := by
  have hne {i j : Fin 6} (h : i ≠ j) : port i ≠ port j :=
    fun he => h (hinj he)
  let a₁ := copyState (port 2) (port 3) value present a
  let a₂ := pushFalseState (port 3) value a₁
  let a₃ := copyState (port 1) (port 5) value present a₂
  let a₄ := transferState (port 5) (port 3) value present a₃
  let a₅ := copyState (port 0) (port 3) value present a₄
  have h₁ := copy_eval (port 2) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a hcopy
  have h₂ := pushFalse_eval (port 3) value a₁
  have hc₂ : a₂.stacks (port 4) = [] := by
    simp [a₂, a₁, pushFalseState, copyState, StackRoutines.copyStacks, hinj.eq_iff, hcopy]
  have h₃ := copy_eval (port 1) (port 5) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a₂ hc₂
  have h₄ := transfer_eval (port 5) (port 3) value present
    (hne (by decide)) hvp a₃
  have hc₄ : a₄.stacks (port 4) = [] := by
    simp [a₄, a₃, a₂, a₁, pushFalseState, copyState, transferState,
      StackRoutines.copyStacks, StackRoutines.transferStacks, hinj.eq_iff, hcopy]
  have h₅ := copy_eval (port 0) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a₄ hc₄
  have hfinal : a₅ = queryState port value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j
      by_cases hp : j = present <;> by_cases hv : j = value <;>
        simp [a₅, a₄, a₃, a₂, a₁, copyState, transferState, pushFalseState,
          queryState, readRegs, hp, hv, hvp]
    · funext j
      by_cases hj : j = port 3
      · subst j
        simp [a₅, a₄, a₃, a₂, a₁, copyState, transferState, pushFalseState,
          queryState, StackRoutines.copyStacks, StackRoutines.transferStacks,
          hinj.eq_iff, hout, hreverse, List.append_assoc]
      · by_cases hj₅ : j = port 5
        · subst j
          simp [a₅, a₄, a₃, a₂, a₁, copyState, transferState, pushFalseState,
            queryState, StackRoutines.copyStacks, StackRoutines.transferStacks,
            hinj.eq_iff, hreverse]
        · simp [a₅, a₄, a₃, a₂, a₁, copyState, transferState, pushFalseState,
            queryState, StackRoutines.copyStacks, StackRoutines.transferStacks, hj, hj₅]
  have ht := h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  change Eval (query port value present) _ a a₅ at ht
  rw [hfinal] at ht
  convert ht using 1
  simp only [queryTime, a₄, a₃, a₂, a₁, copyState, transferState, pushFalseState,
    StackRoutines.copyStacks, StackRoutines.transferStacks]
  simp [hinj.eq_iff, hreverse] <;> omega

theorem query_output (port : Fin 6 → Fin s) (value present : Fin r) (a : State r s) :
    (queryState port value present a).stacks (port 3) =
      a.stacks (port 0) ++ (a.stacks (port 1)).reverse ++ false :: a.stacks (port 2) := by
  simp [queryState]

theorem query_frame (port : Fin 6 → Fin s) (value present : Fin r)
    (a : State r s) (j : Fin s) (hj : j ≠ port 3) :
    (queryState port value present a).stacks j = a.stacks j := by
  simp [queryState, hj]

theorem query_register_frame (port : Fin 6 → Fin s) (value present : Fin r)
    (a : State r s) (j : Fin r) (hv : j ≠ value) (hp : j ≠ present) :
    (queryState port value present a).regs j = a.regs j :=
  StackRoutines.readRegs_frame a.regs value present j none hv hp

theorem queryTime_le (port : Fin 6 → Fin s) (a : State r s) (L M : ℕ)
    (hcontext : (a.stacks (port 0)).length ≤ L)
    (hmask : (a.stacks (port 1)).length + (a.stacks (port 2)).length ≤ M) :
    queryTime port a ≤ 10 * (L + M) + 20 := by
  unfold queryTime
  omega

/-- The feasibility query before any deletion uses the same physical ports. -/
def initialQuery (port : Fin 6 → Fin s) (value present : Fin r) : Cmd r s :=
  .seq (copy (port 2) (port 3) (port 4) value present)
    (copy (port 0) (port 3) (port 4) value present)

def initialQueryState (port : Fin 6 → Fin s) (value present : Fin r)
    (a : State r s) : State r s :=
  ⟨readRegs a.regs value present none,
    Function.update a.stacks (port 3) (a.stacks (port 0) ++ a.stacks (port 2))⟩

theorem initialQuery_eval (port : Fin 6 → Fin s) (hinj : Function.Injective port)
    (value present : Fin r) (hvp : value ≠ present) (a : State r s)
    (hout : a.stacks (port 3) = []) (hcopy : a.stacks (port 4) = []) :
    Eval (initialQuery port value present)
      (7 * (a.stacks (port 0)).length + 7 * (a.stacks (port 2)).length + 10)
      a (initialQueryState port value present a) := by
  have hne {i j : Fin 6} (h : i ≠ j) : port i ≠ port j :=
    fun he => h (hinj he)
  let a₁ := copyState (port 2) (port 3) value present a
  have h₁ := copy_eval (port 2) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a hcopy
  have hc₁ : a₁.stacks (port 4) = [] := by
    simp [a₁, copyState, StackRoutines.copyStacks, hinj.eq_iff, hcopy]
  have h₂ := copy_eval (port 0) (port 3) (port 4) value present
    (hne (by decide)) (hne (by decide)) (hne (by decide)) hvp a₁ hc₁
  have hfinal : copyState (port 0) (port 3) value present a₁ =
      initialQueryState port value present a := by
    apply congrArg₂ StructuredProgram.State.mk
    · exact StackRoutines.readRegs_reset a.regs value present none
    · funext j
      by_cases hj : j = port 3
      · subst j
        simp [a₁, copyState, initialQueryState, StackRoutines.copyStacks,
          hinj.eq_iff, hout]
      · simp [a₁, copyState, initialQueryState, StackRoutines.copyStacks, hj]
  have ht := h₁.seq h₂
  change Eval (initialQuery port value present) _ a
    (copyState (port 0) (port 3) value present a₁) at ht
  rw [hfinal] at ht
  convert ht using 1
  simp [a₁, copyState, StackRoutines.copyStacks, hinj.eq_iff] <;> omega

end Sudoku.RecoveryProgramStack

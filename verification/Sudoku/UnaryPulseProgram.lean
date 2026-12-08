import OAI.Algorithms.SubexponentialSAT.StackRoutines
import OAI.Algorithms.SubexponentialSAT.BitProgramCompile
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-!
A fixed unary-counter conversion used before four-scope mask emission. The
source word's length is the offset; its bit values are immaterial. The actual
instruction table consumes it and prefixes `false^offset ++ [true]` to the
destination. Only the two named registers and stacks are changed.
-/

namespace Sudoku.UnaryPulseProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram

variable {r s : ℕ}

/-- Two register ports, two stack ports, and seven fixed control labels. -/
def program (src dst : Fin s) (value present : Fin r) : Program r s 7 where
  inputStack := src
  outputStack := dst
  entry := 0
  code := ![.set value true 1, .push dst value 2,
    .pop src value present 3, .branch present 4 6,
    .set value false 5, .push dst value 2, .halt]

/-- The full stack transformation, with all untouched stacks retained. -/
def pulseStacks (src dst : Fin s) (stk : Fin s → List Bool) : Fin s → List Bool :=
  Function.update (Function.update stk src []) dst
    (List.replicate (stk src).length false ++ true :: stk dst)

def after (src dst : Fin s) (value present : Fin r)
    (d : StructuredProgram.State r s) : StructuredProgram.State r s :=
  ⟨readRegs d.regs value present none, pulseStacks src dst d.stacks⟩

@[simp] theorem pulseStacks_src (src dst : Fin s) (stk : Fin s → List Bool)
    (hsd : src ≠ dst) : pulseStacks src dst stk src = [] := by
  simp [pulseStacks, hsd]

@[simp] theorem pulseStacks_dst (src dst : Fin s) (stk : Fin s → List Bool) :
    pulseStacks src dst stk dst =
      List.replicate (stk src).length false ++ true :: stk dst := by
  simp [pulseStacks]

theorem pulseStacks_frame (src dst i : Fin s) (stk : Fin s → List Bool)
    (his : i ≠ src) (hid : i ≠ dst) : pulseStacks src dst stk i = stk i := by
  simp [pulseStacks, his, hid]

theorem after_regs_frame (src dst : Fin s) (value present i : Fin r)
    (d : StructuredProgram.State r s) (hiv : i ≠ value) (hip : i ≠ present) :
    (after src dst value present d).regs i = d.regs i := by
  simp [after, readRegs, hiv, hip]

private theorem reset_set (regs : Fin r → Bool) (value present : Fin r) (b : Bool) :
    readRegs (Function.update regs value b) value present none =
      readRegs regs value present none := by
  funext i
  by_cases hp : i = present
  · subst i; simp [readRegs]
  · by_cases hv : i = value
    · subst i; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

private def loopStacks (src dst : Fin s) (stk : Fin s → List Bool) : Fin s → List Bool :=
  Function.update (Function.update stk src []) dst
    (List.replicate (stk src).length false ++ stk dst)

private def loopResult (src dst : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Fin s → List Bool) : Cfg r s 7 :=
  ⟨some 6, readRegs regs value present none, loopStacks src dst stk⟩

private theorem loopStacks_step (src dst : Fin s) (stk : Fin s → List Bool)
    (a : Bool) (xs : List Bool) (hsd : src ≠ dst) (hxs : stk src = a :: xs) :
    loopStacks src dst
      (Function.update (Function.update stk src xs) dst (false :: stk dst)) =
        loopStacks src dst stk := by
  funext i
  by_cases hd : i = dst
  · subst i
    simp [loopStacks, hsd, hxs, List.replicate_succ', List.append_assoc]
  · by_cases hs : i = src
    · subst i; simp [loopStacks, hsd]
    · simp [loopStacks, hs, hd]

/-- Each source bit is popped, tested, replaced by false, and pushed. -/
private theorem loop_trace (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Fin s → List Bool)
    (hxs : stk src = xs) :
    Trace (program src dst value present) (4 * xs.length + 2)
      ⟨some 2, regs, stk⟩ (loopResult src dst value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
    have hst : loopStacks src dst stk = Function.update stk src [] := by
      funext i
      by_cases hd : i = dst
      · subst i; simp [loopStacks, hxs, hsd.symm]
      · simp [loopStacks, hd]
    refine .cons (b := ⟨some 3, readRegs regs value present none,
      Function.update stk src []⟩) ?_ ?_
    · simp [step, program, execInstr, hxs]
    · refine .cons (b := loopResult src dst value present regs stk) ?_ (.refl _)
      simp [step, program, execInstr, loopResult, hst, readRegs_present]
  | cons a xs ih =>
    let regs₁ := readRegs regs value present (some a)
    let regs₂ := Function.update regs₁ value false
    let stk₁ := Function.update stk src xs
    let stk₂ := Function.update stk₁ dst (false :: stk dst)
    have hxs' : stk₂ src = xs := by simp [stk₂, stk₁, hsd]
    have ht := ih regs₂ stk₂ hxs'
    have hst : loopStacks src dst stk₂ = loopStacks src dst stk :=
      loopStacks_step src dst stk a xs hsd hxs
    have ht' : Trace (program src dst value present) (4 * xs.length + 2)
        ⟨some 2, regs₂, stk₂⟩ (loopResult src dst value present regs stk) := by
      simpa only [loopResult, regs₂, reset_set, regs₁,
        StackRoutines.readRegs_reset, hst] using ht
    have total : Trace (program src dst value present)
        (4 * xs.length + 2 + 1 + 1 + 1 + 1)
        ⟨some 2, regs, stk⟩ (loopResult src dst value present regs stk) := by
      refine .cons (b := ⟨some 3, regs₁, stk₁⟩) ?_ ?_
      · simp [step, program, execInstr, hxs, regs₁, stk₁]
      · refine .cons (b := ⟨some 4, regs₁, stk₁⟩) ?_ ?_
        · simp [step, program, execInstr, regs₁, readRegs_present]
        · refine .cons (b := ⟨some 5, regs₂, stk₁⟩) ?_ ?_
          · simp [step, program, execInstr, regs₂]
          · refine .cons (b := ⟨some 2, regs₂, stk₂⟩) ?_ ht'
            simp [step, program, execInstr, regs₂, stk₂, stk₁, hsd.symm]
    simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

/-- Exact execution from arbitrary frame data. The two initialization steps
and the final empty pop, branch, and halt account for the additive five. -/
theorem trace (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present) (d : StructuredProgram.State r s) :
    Trace (program src dst value present) (4 * (d.stacks src).length + 5)
      (d.withPC (some (program src dst value present).entry))
      ((after src dst value present d).withPC none) := by
  let regs₀ := Function.update d.regs value true
  let stk₀ := Function.update d.stacks dst (true :: d.stacks dst)
  have hinit : Trace (program src dst value present) 2
      (d.withPC (some (program src dst value present).entry))
      ⟨some 2, regs₀, stk₀⟩ := by
    apply Computation.Trace.of_iterate
    simp [Function.iterate_succ_apply, step, program, execInstr,
      StructuredProgram.State.withPC, regs₀, stk₀]
  have hsrc : stk₀ src = d.stacks src := by simp [stk₀, hsd]
  have hl := loop_trace src dst value present hsd hvp (d.stacks src) regs₀ stk₀ hsrc
  have hfinish := StackRoutines.halt_after_trace (program src dst value present)
    hl 6 rfl rfl
  have hst : loopStacks src dst stk₀ = pulseStacks src dst d.stacks := by
    funext i
    by_cases hd : i = dst
    · subst i; simp [loopStacks, pulseStacks, stk₀, hsd]
    · by_cases hs : i = src
      · subst i; simp [loopStacks, pulseStacks, hsd]
      · simp [loopStacks, pulseStacks, stk₀, hs, hd]
  have ht := hinit.trans hfinish
  convert ht using 1
  · omega
  · simp [after, loopResult, StructuredProgram.State.withPC, regs₀, reset_set, hst]

abbrev command (src dst : Fin s) (value present : Fin r) : StructuredCalls.Cmd r s :=
  .call (program src dst value present)

/-- The reusable call interface charges every instruction and preserves the
caller's full frame outside the two named stack and register ports. -/
theorem eval (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present) (d : StructuredProgram.State r s) :
    StructuredCalls.Eval (command src dst value present)
      (4 * (d.stacks src).length + 5) d (after src dst value present d) :=
  .call _ (trace src dst value present hsd hvp d)

/-- One fixed primitive machine executes the conversion, with a compilation
factor independent of the offset length and of the untouched frame. -/
theorem primitive (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present) (d : StructuredProgram.State r s) :
    Computation.RunsIn (BitProgram.primitive (program src dst value present)).step
      (primitiveOverhead (program src dst value present) *
        (4 * (d.stacks src).length + 5))
      (primitiveCfg (program src dst value present)
        (d.withPC (some (program src dst value present).entry)))
      (primitiveCfg (program src dst value present)
        ((after src dst value present d).withPC none)) :=
  primitive_trace _ (trace src dst value present hsd hvp d)

end Sudoku.UnaryPulseProgram

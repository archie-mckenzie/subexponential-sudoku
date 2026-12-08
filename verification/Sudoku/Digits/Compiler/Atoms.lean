import OAI.Algorithms.SubexponentialSAT.UnaryForPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Elementary instructions for bounded word expressions. Output words are
prepended in their normal order. Each operation accounts for clearing its
used work stacks and permits arbitrary initial Boolean registers. -/
namespace Sudoku.Frontier.DigitWireLang.Atoms

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

variable {S : ℕ}
abbrev Data (S : ℕ) := State 2 S
abbrev Code (S : ℕ) := Cmd 2 S

def copy (src dst tmp : Fin S) : Code S :=
  .call (StackRoutines.copyProgram src dst tmp 0 1)

theorem copy_eval (src dst tmp : Fin S)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst)
    (d : Data S) (htmp : d.stacks tmp = []) :
    ∃ e, Eval (copy src dst tmp) (7 * (d.stacks src).length + 5) d e ∧
      e.stacks = Function.update d.stacks dst (d.stacks src ++ d.stacks dst) :=
  ⟨⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩,
    .call _ (ListRegisterProgram.copy_run src dst tmp 0 1 hsd hst htd
    (by decide) d.regs d.stacks htmp), rfl⟩

def clear (src : Fin S) : Code S := .call (StackRoutines.clearProgram src 0 1)

theorem clear_eval (src : Fin S) (d : Data S) :
    ∃ e, Eval (clear src) (2 * (d.stacks src).length + 3) d e ∧
      e.stacks = Function.update d.stacks src [] :=
  ⟨⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩,
    .call _ (ListRegisterProgram.clear_run src 0 1 d.regs d.stacks), rfl⟩

private abbrev atom (a : StructuredProgram.Atom 2 S) : Code S := .base (.atom a)

def lit (dst : Fin S) : List Bool → Code S
  | [] => .base .skip
  | b :: bs => .seq (lit dst bs) (.seq (atom (.set 0 b)) (atom (.push dst 0)))

theorem lit_eval (dst : Fin S) (w : List Bool) (d : Data S) :
    ∃ e, Eval (lit dst w) (2 * w.length) d e ∧
      e.stacks = Function.update d.stacks dst (w ++ d.stacks dst) := by
  induction w generalizing d with
  | nil => exact ⟨d, .base (.skip _), (Function.update_eq_self dst d.stacks).symm⟩
  | cons b bs ih =>
    obtain ⟨e, he, hst⟩ := ih d
    have hf := Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 2) b) e)
    have hg := Eval.base (StructuredProgram.Eval.atom (.push dst (0 : Fin 2))
      ((StructuredProgram.Atom.set 0 b).eval e))
    refine ⟨(StructuredProgram.Atom.push dst 0).eval ((StructuredProgram.Atom.set 0 b).eval e), ?_, ?_⟩
    · simpa [lit, Nat.mul_add, Nat.add_assoc] using he.seq (hf.seq hg)
    · simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, execInstr, hst]

private abbrev pop (src : Fin S) := UnaryForPrograms.popCmd (⟨src, 0, 1⟩ : UnaryForPrograms.Ports 2 S)
private abbrev transfer (src dst : Fin S) : Code S :=
  .call (StackRoutines.transferProgram src dst 0 1)

/-- Two transfers after the initial pop maintain the order of the surviving
tail. Both work stacks are empty on return. -/
def drop (src dst tmp : Fin S) : Code S :=
  .seq (pop src) (.seq (transfer src tmp) (transfer tmp dst))

theorem drop_eval (src dst tmp : Fin S)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst)
    (d : Data S) (htmp : d.stacks tmp = []) :
    ∃ t e, Eval (drop src dst tmp) t d e ∧ t ≤ 6 * (d.stacks src).length + 7 ∧
      e.stacks = Function.update (Function.update d.stacks src []) dst
        ((d.stacks src).tail ++ d.stacks dst) := by
  let p : UnaryForPrograms.Ports 2 S := ⟨src, 0, 1⟩
  let a := UnaryForPrograms.popped p d
  let b : Data S := ⟨readRegs a.regs 0 1 none, StackRoutines.transferStacks src tmp a.stacks⟩
  let c : Data S := ⟨readRegs b.regs 0 1 none, StackRoutines.transferStacks tmp dst b.stacks⟩
  have h₀ : Eval (pop src) 1 d a := UnaryForPrograms.pop_eval p d
  have h₁ : Eval (transfer src tmp) _ a b := .call _ (ListRegisterProgram.transfer_run
    src tmp 0 1 hst (by decide) a.regs a.stacks)
  have h₂ : Eval (transfer tmp dst) _ b c := .call _ (ListRegisterProgram.transfer_run
    tmp dst 0 1 htd (by decide) b.regs b.stacks)
  refine ⟨_, c, h₀.seq (h₁.seq h₂), ?_, ?_⟩
  · simp [b, a, p, UnaryForPrograms.popped, StackRoutines.transferStacks,
      hst.symm, htmp, List.length_tail]
    omega
  · funext j
    by_cases hd : j = dst
    · subst j
      simp [c, b, a, p, UnaryForPrograms.popped, StackRoutines.transferStacks,
        hst.symm, htd.symm, hsd.symm, htmp]
    · by_cases ht : j = tmp
      · subst j
        simp [c, b, a, p, UnaryForPrograms.popped, StackRoutines.transferStacks,
          hd, hst.symm, htmp]
      · by_cases hs : j = src
        · subst j
          simp [c, b, a, p, UnaryForPrograms.popped, StackRoutines.transferStacks,
            hd, ht]
        · simp [c, b, a, p, UnaryForPrograms.popped, StackRoutines.transferStacks,
            hd, ht, hs]

end Sudoku.Frontier.DigitWireLang.Atoms

import Sudoku.DPRecordEmitProgram
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-!
# Physical storage operations for the cover-DP family loop

The row machine occupies the first 25 stacks. Ten additional stacks retain
the state enumeration, target, immutable candidate records, membership mask,
budget and infinity sentinel. Copying a table and replacing it are measured
stack programs, including the destruction of the old table.
-/

namespace Sudoku.SmallCoverDPFamilyStorage

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 35
abbrev Code := Cmd 20 35

def HighEq (a b : Data) : Prop :=
  ∀ i : Fin 20, 16 ≤ i.val → b.regs i = a.regs i

theorem HighEq.trans {a b c : Data} (hab : HighEq a b) (hbc : HighEq b c) :
    HighEq a c := fun i hi => (hbc i hi).trans (hab i hi)

def cleared (d : Data) (src : Fin 35) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks src []⟩

def copied (d : Data) (src dst : Fin 35) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update d.stacks dst (d.stacks src ++ d.stacks dst)⟩

def moved (d : Data) (src dst : Fin 35) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks src []) dst
      ((d.stacks src).reverse ++ d.stacks dst)⟩

abbrev clear (src : Fin 35) : Code := .call (StackRoutines.clearProgram src 0 1)
abbrev copy (src dst : Fin 35) : Code :=
  .call (StackRoutines.copyProgram src dst 30 0 1)
abbrev move (src dst : Fin 35) : Code :=
  .call (StackRoutines.transferProgram src dst 0 1)

theorem clear_eval (d : Data) (src : Fin 35) :
    Eval (clear src) (2 * (d.stacks src).length + 3) d (cleared d src) := by
  apply Eval.call
  exact ListRegisterProgram.clear_run src 0 1 d.regs d.stacks

theorem copy_eval (d : Data) (src dst : Fin 35)
    (hsd : src ≠ dst) (hst : src ≠ 30) (htd : (30 : Fin 35) ≠ dst)
    (ht : d.stacks 30 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied d src dst) := by
  apply Eval.call
  exact ListRegisterProgram.copy_run src dst 30 0 1 hsd hst htd (by decide)
    d.regs d.stacks ht

theorem move_eval (d : Data) (src dst : Fin 35) (hsd : src ≠ dst) :
    Eval (move src dst) (3 * (d.stacks src).length + 3) d (moved d src dst) := by
  apply Eval.call
  exact ListRegisterProgram.transfer_run src dst 0 1 hsd (by decide) d.regs d.stacks

theorem cleared_high (d : Data) (src : Fin 35) : HighEq d (cleared d src) := by
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; simp at hi
  have h1 : i ≠ 1 := by intro h; subst i; simp at hi
  simp [cleared, readRegs, h0, h1]

theorem copied_high (d : Data) (src dst : Fin 35) : HighEq d (copied d src dst) := by
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; simp at hi
  have h1 : i ≠ 1 := by intro h; subst i; simp at hi
  simp [copied, readRegs, h0, h1]

theorem moved_high (d : Data) (src dst : Fin 35) : HighEq d (moved d src dst) := by
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; simp at hi
  have h1 : i ≠ 1 := by intro h; subst i; simp at hi
  simp [moved, readRegs, h0, h1]

/-- The next table is kept in forward wire order. Both transfers are charged;
the first reverses the word and the second restores it. -/
abbrev replaceTable : Code := .seq (clear 14) (.seq (move 16 30) (move 30 14))

def replaced (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks 14 (d.stacks 16)) 16 []⟩

theorem replaceTable_eval (d : Data) (ht : d.stacks 30 = []) :
    Eval replaceTable (2 * (d.stacks 14).length + 6 * (d.stacks 16).length + 9)
      d (replaced d) := by
  have h := (clear_eval d 14).seq
    ((move_eval (cleared d 14) 16 30 (by decide)).seq
      (move_eval (moved (cleared d 14) 16 30) 30 14 (by decide)))
  have hs : moved (moved (cleared d 14) 16 30) 30 14 = replaced d := by
    apply congrArg₂ StructuredProgram.State.mk
    · simp [moved, cleared, replaced, StackRoutines.readRegs_reset]
    · funext i
      by_cases h14 : i = 14
      · subst i; simp [moved, cleared, replaced, ht]
      by_cases h16 : i = 16
      · subst i; simp [moved, cleared, replaced, ht]
      by_cases h30 : i = 30
      · subst i; simp [moved, cleared, replaced, ht]
      simp [moved, cleared, replaced, ht, h14, h16, h30]
  rw [hs] at h
  convert h using 1
  simp [moved, cleared, ht]
  omega

theorem replaced_high (d : Data) : HighEq d (replaced d) := by
  intro i hi
  have h0 : i ≠ 0 := by intro h; subst i; simp at hi
  have h1 : i ≠ 1 := by intro h; subst i; simp at hi
  simp [replaced, readRegs, h0, h1]

def parseRegs : Fin 3 → Fin 20 := Fin.castAdd 17
def parsePorts (dst : Fin 35) : Fin 4 → Fin 35 := ![34, dst, 28, 29]

abbrev parseFrame (dst : Fin 35) : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.parseFrameProgram parseRegs (parsePorts dst))

theorem parseFrame_eval (dst : Fin 35) (hdst : dst = 12 ∨ dst = 15)
    (d : Data) (bits tail : List Bool)
    (hsource : d.stacks 34 = Encoding.frame bits ++ tail)
    (hd : d.stacks dst = []) (ht : d.stacks 29 = []) :
    ∃ e : Data, Eval (parseFrame dst) (9 * bits.length + 8) d e ∧
      e.stacks = Function.update (Function.update d.stacks 34 tail) dst bits ∧ HighEq d e := by
  have hr : Function.Injective parseRegs := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 20 => x.val) h
  have hp : Function.Injective (parsePorts dst) := by
    rcases hdst with rfl | rfl <;> intro i j h <;>
      fin_cases i <;> fin_cases j <;> simp_all [parsePorts]
  obtain ⟨e, he, hs, hf⟩ := DPRecordEmitProgram.parseFrame_lifted_eval parseRegs (parsePorts dst)
    hr hp d bits tail hsource hd ht
  refine ⟨e, he, hs, ?_⟩
  intro i hi
  apply hf
  rintro ⟨j, hj⟩
  have hv := congrArg (fun x : Fin 20 => x.val) hj
  have hjlt := j.isLt
  simp [parseRegs] at hv
  omega

abbrev readPair : Code := .seq (parseFrame 12) (parseFrame 15)

theorem readPair_eval (d : Data) (edge weight tail : List Bool)
    (hsource : d.stacks 34 = Encoding.frame edge ++ Encoding.frame weight ++ tail)
    (he : d.stacks 12 = []) (hw : d.stacks 15 = []) (ht : d.stacks 29 = []) :
    ∃ e : Data, Eval readPair (9 * edge.length + 9 * weight.length + 16) d e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks 34 tail)
        12 edge) 15 weight ∧ HighEq d e := by
  obtain ⟨a, ha, has, har⟩ := parseFrame_eval 12 (Or.inl rfl) d edge
    (Encoding.frame weight ++ tail) (by simpa [List.append_assoc] using hsource) he ht
  obtain ⟨e, hb, hbs, hbr⟩ := parseFrame_eval 15 (Or.inr rfl) a weight tail
    (by simp [has]) (by simpa [has] using hw) (by simpa [has] using ht)
  refine ⟨e, ?_, ?_, har.trans hbr⟩
  · convert ha.seq hb using 1 <;> omega
  · rw [hbs, has]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> simp_all

abbrev cleanupPair : Code := .seq (clear 12) (clear 15)

def pairCleared (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update (Function.update d.stacks 12 []) 15 []⟩

theorem cleanupPair_eval (d : Data) :
    Eval cleanupPair (2 * (d.stacks 12).length + 2 * (d.stacks 15).length + 6)
      d (pairCleared d) := by
  have h := (clear_eval d 12).seq (clear_eval (cleared d 12) 15)
  have hs : cleared (cleared d 12) 15 = pairCleared d := by
    apply congrArg₂ StructuredProgram.State.mk
    · simp [cleared, pairCleared, StackRoutines.readRegs_reset]
    · rfl
  rw [hs] at h
  have hl : ((cleared d 12).stacks 15).length = (d.stacks 15).length := by
    simp [cleared]
  rw [hl] at h
  convert h using 1
  omega

end Sudoku.SmallCoverDPFamilyStorage

import Sudoku.SmallCoverDPFamilyStep
import Sudoku.SmallCoverDPFamilyBounds

/-!
# Executing the complete candidate-family loop

The selection word has exactly one bit for each immutable candidate record.
Thus deletions never change candidate ranks or their canonical weights. The
proof below composes the actual body executions, with no evaluator or
per-iteration runtime premise supplied by a caller.
-/

namespace Sudoku.SmallCoverDPFamilyExecution

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SmallCoverDPFamilyStorage
open SmallCoverDPFamilyProgram
open SmallCoverDPFamilyStep (Ready nextTable bodyBudget peeked)
open SmallCoverDPFamilyBounds (Complete Closed)

def Compatible (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) : Prop :=
  ∀ p ∈ family, p.1.length = target.length ∧ Closed masks p.1

/-- This budget follows the real loop: one measured body followed by one
guard transition, and the final failed guard. -/
def loopBudget (masks : List (List Bool)) (target : List Bool) :
    List (List Bool × List Bool) → List Bool → List (List Bool × List Bool) → ℕ
  | [], _, _ => 1
  | (edge, weight) :: rest, selection, table =>
      bodyBudget masks target table edge weight + 1 +
        loopBudget masks target rest selection.tail
          (nextTable masks target table edge weight (selection.head?.getD false))

theorem next_complete (masks : List (List Bool)) (target : List Bool)
    (table : List (List Bool × List Bool)) (edge weight : List Bool) (selected : Bool)
    (hc : Complete masks table) :
    Complete masks (nextTable masks target table edge weight selected) := by
  unfold nextTable
  split
  · exact SmallCoverDPFamilyBounds.updated_complete masks table edge weight
  · exact hc

/-- Complete execution of the fixed outer while loop on a well-formed
candidate stream and an equally long membership word. -/
theorem loop_eval (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (d : Data)
    (hready : Ready d) (hcomplete : Complete masks table)
    (hcompatible : Compatible masks target family)
    (hselection : selection.length = family.length)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h25 : d.stacks 25 = Encoding.encodeList id masks)
    (h26 : d.stacks 26 = target) (h31 : d.stacks 31 = selection)
    (h34 : d.stacks 34 = Subexp.SelectorProgram.rawRecords family)
    (hguard : d.regs 16 = (Subexp.SelectorProgram.rawRecords family).head?.isSome) :
    ∃ n ≤ loopBudget masks target family selection table, ∃ e : Data,
      Eval loop n d e ∧ Ready e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks 14
        (Subexp.SelectorProgram.rawRecords (runTables masks target family selection table)))
          31 []) 34 [] ∧ e.regs 16 = false := by
  induction family generalizing selection table d with
  | nil =>
    have hsel : selection = [] := List.length_eq_zero_iff.mp hselection
    have h31nil : d.stacks 31 = [] := h31.trans hsel
    have hflag : d.regs 16 = false := by simpa [Subexp.SelectorProgram.rawRecords] using hguard
    refine ⟨1, le_rfl, d, Eval.while_false hflag, hready, ?_, hflag⟩
    funext i
    by_cases h14i : i = 14
    · subst i; simp [runTables, h14]
    by_cases h31i : i = 31
    · subst i; simp [h31nil]
    by_cases h34i : i = 34
    · subst i; simp [h34, Subexp.SelectorProgram.rawRecords]
    simp [h14i, h31i, h34i]
  | cons pair rest ih =>
    rcases pair with ⟨edge, weight⟩
    cases selection with
    | nil => simp at hselection
    | cons selected selection =>
      have hlen : selection.length = rest.length := by simpa using hselection
      obtain ⟨hwidth, hclosed⟩ := hcompatible (edge, weight) (by simp)
      have hvalid := SmallCoverDPFamilyBounds.valid_of_complete masks table edge hcomplete hclosed
      have htail : Compatible masks target rest :=
        fun p hp => hcompatible p (by simp [hp])
      have hstart : d.stacks 34 = Encoding.frame edge ++ Encoding.frame weight ++
          Subexp.SelectorProgram.rawRecords rest := by
        simpa [Subexp.SelectorProgram.rawRecords, List.append_assoc] using h34
      obtain ⟨nb, hnb, middle, hb, hr, hs, hg⟩ :=
        SmallCoverDPFamilyStep.body_eval d masks target table edge weight
          (Subexp.SelectorProgram.rawRecords rest) selected selection hready
          h14 h25 h26 h31 hstart hwidth hvalid
      let next := nextTable masks target table edge weight selected
      obtain ⟨nr, hnr, final, hf, hfr, hfs, hfg⟩ := ih selection next middle hr
        (next_complete masks target table edge weight selected hcomplete) htail hlen
        (by simp [hs, next]) (by simpa [hs] using h25) (by simpa [hs] using h26)
        (by simp [hs]) (by simp [hs]) hg
      have htrue : d.regs 16 = true := by
        rw [hguard]
        cases edge <;> simp [Subexp.SelectorProgram.rawRecords, Encoding.frame]
      refine ⟨nb + nr + 1, ?_, final,
        Eval.while_true htrue hb hf, hfr, ?_, hfg⟩
      · simp only [loopBudget, List.head?_cons, Option.getD_some, List.tail_cons]
        dsimp [next] at hnr
        omega
      · rw [hfs, hs]
        simp only [runTables]
        change Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update d.stacks 14
            (Subexp.SelectorProgram.rawRecords next)) 31 selection) 34
              (Subexp.SelectorProgram.rawRecords rest)) 14
                (Subexp.SelectorProgram.rawRecords (runTables masks target rest selection next)))
                  31 []) 34 [] = _
        funext i
        by_cases h14i : i = 14
        · subst i; rfl
        by_cases h31i : i = 31
        · subst i; simp
        by_cases h34i : i = 34
        · subst i; simp
        simp [h14i, h31i, h34i]

/-- Copying the immutable family is part of the execution bound. The
family input, global states, target, budget and sentinel survive unchanged. -/
theorem command_eval (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (d : Data)
    (hready : Ready d) (hcomplete : Complete masks table)
    (hcompatible : Compatible masks target family)
    (hselection : selection.length = family.length)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h25 : d.stacks 25 = Encoding.encodeList id masks)
    (h26 : d.stacks 26 = target)
    (h27 : d.stacks 27 = Subexp.SelectorProgram.rawRecords family)
    (h31 : d.stacks 31 = selection) (h34 : d.stacks 34 = []) :
    ∃ n ≤ 7 * (Subexp.SelectorProgram.rawRecords family).length + 6 +
      loopBudget masks target family selection table, ∃ e : Data,
      Eval command n d e ∧ Ready e ∧
      e.stacks = Function.update (Function.update d.stacks 14
        (Subexp.SelectorProgram.rawRecords (runTables masks target family selection table)))
          31 [] ∧ e.regs 16 = false := by
  have h30 := hready 30 (by decide)
  let a := copied d 27 34
  let b := peeked a
  have hc := copy_eval d 27 34 (by decide) (by decide) (by decide) h30
  have hp := SmallCoverDPFamilyStep.peek_eval a
  have hbr : Ready b := by
    intro i hi
    have h34i : i ≠ 34 := by intro h; subst i; simp at hi
    simpa [b, peeked, a, copied, h34i] using hready i hi
  obtain ⟨n, hn, e, he, hr, hs, hg⟩ := loop_eval masks target family selection table b
    hbr hcomplete hcompatible hselection
    (by simpa [b, peeked, a, copied] using h14)
    (by simpa [b, peeked, a, copied] using h25)
    (by simpa [b, peeked, a, copied] using h26)
    (by simpa [b, peeked, a, copied] using h31)
    (by simp [b, peeked, a, copied, h27, h34])
    (by simp [b, a, copied, h27, h34])
  refine ⟨(7 * (d.stacks 27).length + 5) + (1 + n), by rw [h27]; omega,
    e, hc.seq (hp.seq he), hr, ?_, hg⟩
  rw [hs]
  funext i
  by_cases h34i : i = 34
  · subst i; simp [b, peeked, a, copied, h34]
  by_cases h14i : i = 14
  · subst i; simp [b, peeked, a, copied]
  by_cases h31i : i = 31
  · subst i; simp [b, peeked, a, copied]
  simp [b, peeked, a, copied, h34i, h14i, h31i]

theorem primitive_family (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool)
    (table : List (List Bool × List Bool)) (d : Data)
    (hready : Ready d) (hcomplete : Complete masks table)
    (hcompatible : Compatible masks target family)
    (hselection : selection.length = family.length)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h25 : d.stacks 25 = Encoding.encodeList id masks)
    (h26 : d.stacks 26 = target)
    (h27 : d.stacks 27 = Subexp.SelectorProgram.rawRecords family)
    (h31 : d.stacks 31 = selection) (h34 : d.stacks 34 = []) :
    ∃ e : Data, Ready e ∧
      e.stacks = Function.update (Function.update d.stacks 14
        (Subexp.SelectorProgram.rawRecords (runTables masks target family selection table))) 31 [] ∧
      Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
        (7 * (7 * (Subexp.SelectorProgram.rawRecords family).length + 7 +
          loopBudget masks target family selection table))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (d.withPC (some program.entry)))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (e.withPC none)) := by
  obtain ⟨n, hn, e, he, hr, hs, hg⟩ := command_eval masks target family selection table d
    hready hcomplete hcompatible hselection h14 h25 h26 h27 h31 h34
  refine ⟨e, hr, hs, SqrtLogSpace.GuardedCompiler.primitive_execution program ?_⟩
  exact ⟨n + 1, by omega, compiled_halt_trace he 27 14⟩

end Sudoku.SmallCoverDPFamilyExecution

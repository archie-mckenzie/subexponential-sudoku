import Sudoku.SmallCoverDPQueryEntry
import Sudoku.SmallCoverDPInitializeLift
import Sudoku.SmallCoverDPFamilyRuntime
import Sudoku.SmallCoverDPQueryReadout

/-!
# A single finite weighted-cover query program

The actual command parses one input word, initializes the materialized
table, executes the complete candidate loop, looks up the target and compares
the binary optimum with the binary budget. Its output stack contains the
decision bit; the optimum word remains available on stack0. All machine
register, stack and control sizes are independent of the input dimensions.
-/

namespace Sudoku.SmallCoverDPQueryProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SmallCoverDPFamilyStorage (Data Code)
open SmallCoverDPFamilyBounds (Complete)

def initialTable (sentinel : List Bool) (masks : List (List Bool)) :
    List (List Bool × List Bool) :=
  masks.reverse.map (fun mask => (mask, SmallCoverDPInitializeProgram.initial sentinel mask))

def finalTable (sentinel : List Bool) (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool) :=
  SmallCoverDPFamilyProgram.runTables masks target family selection (initialTable sentinel masks)

theorem initial_complete (sentinel : List Bool) (masks : List (List Bool)) :
    Complete masks (initialTable sentinel masks) := by
  intro mask hm
  refine ⟨SmallCoverDPInitializeProgram.initial sentinel mask, ?_⟩
  exact AssociativeTableLookup.lookup_graph id Function.injective_id masks.reverse
    (SmallCoverDPInitializeProgram.initial sentinel) mask (by simpa using hm)

def InputReady (d : Data) : Prop :=
  ∀ i : Fin 35, i ∉ ([25,26,27,31,32,33] : List (Fin 35)) → d.stacks i = []

abbrev preparedCommand : Code := .seq SmallCoverDPInitializeLift.command
  (.seq SmallCoverDPFamilyProgram.command SmallCoverDPQueryReadout.commandDecision)

abbrev command : Code := .seq SmallCoverDPQueryEntry.command preparedCommand
def program := compiled command (0 : Fin 35) 1

def initializationCost (sentinel : List Bool) (masks : List (List Bool)) (K : ℕ) : ℕ :=
  7 * (Encoding.encodeList id masks).length + 9 +
    masks.length * (25 * K + 15 * sentinel.length + 46)

def preparedCost (sentinel : List Bool) (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection budget bits : List Bool) (K : ℕ) : ℕ :=
  initializationCost sentinel masks K +
    (7 * (Subexp.SelectorProgram.rawRecords family).length + 6 +
      SmallCoverDPFamilyExecution.loopBudget masks target family selection (initialTable sentinel masks)) +
    (SmallCoverDPQueryReadout.optimumCost (finalTable sentinel masks target family selection) target bits +
      20 * (bits.length + budget.length + 1))

/-- The entire prepared query executes actual initialization, candidate
iteration, target lookup and numeric comparison. -/
theorem prepared_eval (d : Data) (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K : ℕ)
    (hready : InputReady d) (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks)
    (h25 : d.stacks 25 = Encoding.encodeList id masks) (h26 : d.stacks 26 = target)
    (h27 : d.stacks 27 = Subexp.SelectorProgram.rawRecords family)
    (h31 : d.stacks 31 = selection) (h32 : d.stacks 32 = budget)
    (h33 : d.stacks 33 = sentinel) :
    ∃ bits, (finalTable sentinel masks target family selection).lookup target = some bits ∧
      ∃ n ≤ preparedCost sentinel masks target family selection budget bits K, ∃ e : Data,
        Eval preparedCommand n d e ∧
        e.stacks = Function.update (Function.update
          (Function.update (Function.update d.stacks 14
            (Subexp.SelectorProgram.rawRecords (finalTable sentinel masks target family selection)))
              31 []) 0 bits) 1 [SmallCoverDPQueryReadout.answer bits budget] := by
  obtain ⟨ni, hni, a, ha, has, har⟩ := SmallCoverDPInitializeLift.command_eval d sentinel masks K hm
    (hready 9 (by decide)) (hready 10 (by decide)) (hready 11 (by decide))
    (hready 12 (by decide)) (hready 14 (by decide)) (hready 30 (by decide)) h25 h33
  have haReady : SmallCoverDPFamilyStep.Ready a := by
    intro i hi
    have h14i : i ≠ 14 := by intro h; subst i; simp at hi
    have hi' : i ∉ ([25,26,27,31,32,33] : List (Fin 35)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    simpa [has, h14i] using hready i hi'
  have ha14 : a.stacks 14 = Subexp.SelectorProgram.rawRecords (initialTable sentinel masks) := by
    simp [has, SmallCoverDPInitializeLift.table, initialTable]
  obtain ⟨nf, hnf, b, hb, hbr, hbs, hbg⟩ := SmallCoverDPFamilyExecution.command_eval
    masks target family selection (initialTable sentinel masks) a haReady
    (initial_complete sentinel masks) hcompatible hselection ha14
    (by simpa [has] using h25) (by simpa [has] using h26)
    (by simpa [has] using h27) (by simpa [has] using h31)
    (by simpa [has] using hready 34 (by decide))
  have hcomplete : Complete masks (finalTable sentinel masks target family selection) :=
    SmallCoverDPFamilyBounds.runTables_complete masks target family selection
      (initialTable sentinel masks) (initial_complete sentinel masks)
  obtain ⟨bits, hbits⟩ := hcomplete target hTarget
  have hb26 : b.stacks 26 = target := by simpa [hbs, has] using h26
  have hb32 : b.stacks 32 = budget := by simpa [hbs, has] using h32
  have hempty : ∀ i ∈ ([0,1,6,7,10,18,19,20,21,22,23,24,30] : List (Fin 35)),
      b.stacks i = [] := by
    intro i hi
    apply hbr i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨nr, hnr, e, he, hes, her, hel⟩ := SmallCoverDPQueryReadout.commandDecision_eval
    b (finalTable sentinel masks target family selection) bits
    (by simp [hbs, finalTable]) (by simpa [hb26] using hbits) hempty
  refine ⟨bits, hbits, ni + (nf + nr), ?_, e, ha.seq (hb.seq he), ?_⟩
  · rw [hb26, hb32] at hnr
    unfold preparedCost initializationCost
    omega
  · rw [hes, hb32, hbs, has]
    funext i
    simp [finalTable]

def input (sentinel : List Bool) (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection budget : List Bool) : List Bool :=
  SmallCoverDPQueryEntry.input (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel selection

def sourceCost (sentinel : List Bool) (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection budget bits : List Bool) (K : ℕ) : ℕ :=
  SmallCoverDPQueryEntry.cost (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel selection +
      preparedCost sentinel masks target family selection budget bits K + 1

/-- A genuine ordinary input-to-halt run of one fixed Boolean-stack program. -/
theorem program_runs (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks) :
    ∃ bits, (finalTable sentinel masks target family selection).lookup target = some bits ∧
      ∃ e : Data,
        RunsIn program (sourceCost sentinel masks target family selection budget bits K)
          (initial program (input sentinel masks target family selection budget)) (e.withPC none) ∧
        e.stacks 0 = bits ∧ e.stacks 1 = [SmallCoverDPQueryReadout.answer bits budget] := by
  obtain ⟨regs, hp⟩ := SmallCoverDPQueryEntry.command_initial (fun _ => false)
    (Encoding.encodeList id masks) target (Subexp.SelectorProgram.rawRecords family)
      budget sentinel selection
  let d := SmallCoverDPQueryEntry.preparedData regs (Encoding.encodeList id masks) target
    (Subexp.SelectorProgram.rawRecords family) budget sentinel selection
  have hready : InputReady d := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨h25,h26,h27,h31,h32,h33⟩ := hi
    simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared,
      h25,h26,h27,h31,h32,h33]
  obtain ⟨bits, hbits, n, hn, e, he, hs⟩ := prepared_eval d sentinel masks target family
    selection budget K hready hm hcompatible hselection hTarget
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
    (by simp [d, SmallCoverDPQueryEntry.preparedData, SmallCoverDPQueryEntry.prepared])
  refine ⟨bits, hbits, e, ?_, by simp [hs], by simp [hs]⟩
  refine ⟨_, Nat.add_le_add_right (Nat.add_le_add_left hn _) 1, ?_⟩
  have htr := compiled_halt_trace (hp.seq he) (0 : Fin 35) 1
  have hinit :
      (SmallCoverDPQueryEntry.initialData (fun _ => false)
        (input sentinel masks target family selection budget)).withPC (some program.entry) =
      initial program (input sentinel masks target family selection budget) := by
    change Cfg.mk (some program.entry) (fun _ => false)
      (Function.update (fun _ => []) 0 (input sentinel masks target family selection budget)) =
      Cfg.mk (some program.entry) (fun _ => false)
        (fun i => if i = (0 : Fin 35) then input sentinel masks target family selection budget else [])
    apply congrArg (fun wordStore => Cfg.mk (some program.entry) (fun _ => false) wordStore)
    funext i
    simp only [Function.update_apply]
  change Trace program _
    ((SmallCoverDPQueryEntry.initialData (fun _ => false)
      (input sentinel masks target family selection budget)).withPC (some program.entry))
    (e.withPC none) at htr
  rw [hinit] at htr
  exact htr

/-- The source execution compiles to the actual primitive tape machine with
the fixed compiler overhead. The returned decision is a numeric comparison. -/
theorem primitive_query (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks) :
    ∃ bits, (finalTable sentinel masks target family selection).lookup target = some bits ∧
      (SqrtLogSpace.GuardedCompiler.primitive program).OutputsInTime
        (input sentinel masks target family selection budget)
        (SmallCoverDPQueryReadout.answer bits budget)
        (7 * sourceCost sentinel masks target family selection budget bits K) := by
  obtain ⟨bits, hb, e, he, h0, h1⟩ := program_runs sentinel masks target family selection budget K
    hm hcompatible hselection hTarget
  obtain ⟨c, hc, hs, ht⟩ := SqrtLogSpace.GuardedCompiler.primitive_word_execution program
    he rfl h1
  exact ⟨bits, hb, c, hc, by simpa using hs⟩

end Sudoku.SmallCoverDPQueryProgram

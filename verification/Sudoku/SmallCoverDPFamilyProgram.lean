import Sudoku.SmallCoverDPFamilyStorage
import Sudoku.SmallCoverDPEdgeFilter
import Sudoku.SmallCoverDPRowExecution

/-!
# Fixed-control iteration over the available family

Candidate records have stable order and binary weights. A separate runtime
membership word supplies one selection bit per record. The finite loop
parses both record frames, checks selection and containment in the target,
and invokes the fixed table-row program. The immutable candidate stream and
global state enumeration remain available for subsequent recovery queries.
-/

namespace Sudoku.SmallCoverDPFamilyProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SmallCoverDPFamilyStorage

def rowRegs : Fin 16 → Fin 20 := Fin.castAdd 4
def rowPorts : Fin 25 → Fin 35 := Fin.castAdd 10

abbrev row : Code := .call (ProgramLinking.liftProgram
  SmallCoverDPRowExecution.program rowRegs rowPorts)

def localState (d : Data) : State 16 25 :=
  ⟨d.regs ∘ rowRegs, d.stacks ∘ rowPorts⟩

def RowReady (d : Data) : Prop :=
  SmallCoverDPRowProgram.Quiet (localState d)

theorem rowRegs_injective : Function.Injective rowRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 20 => x.val) h

theorem rowPorts_injective : Function.Injective rowPorts := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 35 => x.val) h

private theorem embed_local (d : Data) :
    embedState rowRegs rowPorts d (localState d) = d := by
  apply ExecClauseLookupProgram.embed_eq _ _ rowRegs_injective rowPorts_injective
  · intro i; rfl
  · intro i hi; rfl
  · intro i; rfl
  · intro i hi; rfl

/-- Relocation of the whole row routine into the family machine. All ten
additional stacks and four outer control bits are preserved by relocation. -/
theorem row_eval (d : Data) (table : List (List Bool × List Bool))
    (edge weight : List Bool) (masks : List (List Bool))
    (hquiet : RowReady d)
    (h9 : d.stacks 9 = Encoding.encodeList id masks)
    (h12 : d.stacks 12 = edge)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h15 : d.stacks 15 = weight) (h16 : d.stacks 16 = [])
    (hvalid : ∀ mask ∈ masks, SmallCoverDPRowExecution.ValidMask table edge mask) :
    ∃ n ≤ 4 + RecordPrograms.budget
      (SmallCoverDPRowExecution.stepCost table edge weight) masks, ∃ e : Data,
      Eval row n d e ∧
      e.stacks = Function.update (Function.update d.stacks 9 []) 16
        (Subexp.SelectorProgram.rawRecords (masks.reverse.map (fun mask =>
          (mask, SmallCoverDPCellProgram.result table edge weight mask)))) ∧ HighEq d e := by
  let base := localState d
  have hp : SmallCoverDPRowExecution.Prepared table edge weight base :=
    ⟨hquiet, h12, h14, h15⟩
  obtain ⟨n, next, hn, hnq, ho, he⟩ := SmallCoverDPRowExecution.command_eval
    table edge weight masks base hp hvalid (base.regs 13) (base.regs 14) (base.regs 15)
  have hin : RecordPrograms.state SmallCoverDPRowProgram.ports base
      (base.regs 13) (base.regs 14) (base.regs 15) (Encoding.encodeList id masks) [] = base := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · exact h9
    · exact SmallCoverDPRowProgram.Quiet.payload_empty hquiet
  rw [hin] at he
  let final := RecordPrograms.state SmallCoverDPRowProgram.ports next false true false [] []
  have hcall := eval_call_lifted SmallCoverDPRowExecution.program rowRegs rowPorts d
    rowRegs_injective rowPorts_injective (compiled_halt_trace he 9 16)
  rw [embed_local] at hcall
  refine ⟨n + 1, by omega, embedState rowRegs rowPorts d final, hcall, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, rowPorts j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ rowPorts_injective]
      rcases hnq with ⟨hq, hedge, htable, hweight⟩
      have hout : next.stacks 16 = Subexp.SelectorProgram.rawRecords
          (masks.reverse.map (fun mask =>
            (mask, SmallCoverDPCellProgram.result table edge weight mask))) := by
        simpa [base, localState, rowPorts, h16] using ho
      by_cases h9j : j = 9
      · subst j; simp [final, RecordPrograms.state, SmallCoverDPRowProgram.ports, rowPorts]
      by_cases h16j : j = 16
      · subst j
        simp [final, RecordPrograms.state, SmallCoverDPRowProgram.ports, rowPorts, hout]
      have h9v : rowPorts j ≠ 9 := by
        intro hh
        apply h9j
        apply Fin.ext
        exact congrArg (fun x : Fin 35 => x.val) hh
      have h16v : rowPorts j ≠ 16 := by
        intro hh
        apply h16j
        apply Fin.ext
        exact congrArg (fun x : Fin 35 => x.val) hh
      simp only [Function.update_of_ne h16v, Function.update_of_ne h9v]
      by_cases h12j : j = 12
      · subst j
        simpa [final, RecordPrograms.state, SmallCoverDPRowProgram.ports, rowPorts, h12]
          using hedge
      by_cases h14j : j = 14
      · subst j
        simpa [final, RecordPrograms.state, SmallCoverDPRowProgram.ports, rowPorts, h14]
          using htable
      by_cases h15j : j = 15
      · subst j
        simpa [final, RecordPrograms.state, SmallCoverDPRowProgram.ports, rowPorts, h15]
          using hweight
      have hj : j ∉ ([9,12,14,15,16] : List (Fin 25)) := by
        simp [h9j, h12j, h14j, h15j, h16j]
      have hnext := hq j hj
      have hbefore := hquiet j hj
      by_cases h11j : j = 11
      · subst j
        simpa [final, RecordPrograms.state, SmallCoverDPRowProgram.ports,
          localState, rowPorts] using hbefore.symm
      simpa [final, RecordPrograms.state, SmallCoverDPRowProgram.ports,
        h9j, h11j, localState] using hnext.trans hbefore.symm
    · rw [embedState_stack_frame _ _ _ _ i hi]
      have h9i : i ≠ 9 := by intro h; exact hi ⟨9, h.symm⟩
      have h16i : i ≠ 16 := by intro h; exact hi ⟨16, h.symm⟩
      simp [h9i, h16i]
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hv := congrArg (fun x : Fin 20 => x.val) hj
    have hjlt := j.isLt
    simp [rowRegs] at hv
    omega

/-- Refresh the mask stream from the preserved enumeration, execute one
whole row, then replace the materialized table without reversing its wire. -/
abbrev updateTable : Code := .seq (copy 25 9) (.seq row replaceTable)

def updatedTable (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge weight : List Bool) : List (List Bool × List Bool) :=
  masks.reverse.map (fun mask => (mask, SmallCoverDPCellProgram.result table edge weight mask))

def updateBudget (masks : List (List Bool)) (table : List (List Bool × List Bool))
    (edge weight : List Bool) : ℕ :=
  7 * (Encoding.encodeList id masks).length +
    2 * (Subexp.SelectorProgram.rawRecords table).length +
    6 * (Subexp.SelectorProgram.rawRecords (updatedTable masks table edge weight)).length +
    RecordPrograms.budget (SmallCoverDPRowExecution.stepCost table edge weight) masks + 18

theorem updateTable_eval (d : Data) (table : List (List Bool × List Bool))
    (edge weight : List Bool) (masks : List (List Bool))
    (hquiet : RowReady d) (h9 : d.stacks 9 = [])
    (h12 : d.stacks 12 = edge)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h15 : d.stacks 15 = weight) (h16 : d.stacks 16 = [])
    (h25 : d.stacks 25 = Encoding.encodeList id masks) (h30 : d.stacks 30 = [])
    (hvalid : ∀ mask ∈ masks, SmallCoverDPRowExecution.ValidMask table edge mask) :
    ∃ n ≤ updateBudget masks table edge weight, ∃ e : Data,
      Eval updateTable n d e ∧
      e.stacks = Function.update d.stacks 14
        (Subexp.SelectorProgram.rawRecords (updatedTable masks table edge weight)) ∧
      HighEq d e := by
  let a := copied d 25 9
  have hc := copy_eval d 25 9 (by decide) (by decide) (by decide) h30
  have haq : RowReady a := by
    intro i hi
    have hb := hquiet i hi
    have hi9 : i ≠ 9 := by
      intro h
      subst i
      simp at hi
    have hip : rowPorts i ≠ 9 := by
      intro h
      apply hi9
      apply Fin.ext
      exact congrArg (fun x : Fin 35 => x.val) h
    simpa [RowReady, localState, a, copied, hip] using hb
  obtain ⟨n, hn, b, hb, hbs, hbr⟩ := row_eval a table edge weight masks haq
    (by simp [a, copied, h25, h9])
    (by simpa [a, copied] using h12)
    (by simpa [a, copied] using h14)
    (by simpa [a, copied] using h15)
    (by simpa [a, copied] using h16) hvalid
  have hb30 : b.stacks 30 = [] := by simpa [hbs, a, copied] using h30
  have hr := replaceTable_eval b hb30
  refine ⟨(7 * (d.stacks 25).length + 5) +
    (n + (2 * (b.stacks 14).length + 6 * (b.stacks 16).length + 9)), ?_,
    replaced b, hc.seq (hb.seq hr), ?_, (copied_high d 25 9).trans (hbr.trans (replaced_high b))⟩
  · have hb14 : b.stacks 14 = Subexp.SelectorProgram.rawRecords table := by
      simpa [hbs, a, copied] using h14
    have hb16 : b.stacks 16 =
        Subexp.SelectorProgram.rawRecords (updatedTable masks table edge weight) := by
      simp [hbs, updatedTable]
    rw [h25, hb14, hb16]
    unfold updateBudget
    omega
  · rw [show (replaced b).stacks =
        Function.update (Function.update b.stacks 14 (b.stacks 16)) 16 [] from rfl, hbs]
    funext i
    by_cases hi9 : i = 9
    · subst i; simp [a, copied, h9]
    by_cases hi16 : i = 16
    · subst i; simp [a, copied, h16]
    by_cases hi14 : i = 14
    · subst i; simp [a, copied, updatedTable]
    simp [a, copied, updatedTable, hi9, hi16, hi14]

abbrev peek : Code := .base (.atom (.peek 34 19 16))

abbrev body : Code := .seq readPair
  (.seq SmallCoverDPEdgeFilter.command
    (.seq (.ite 17 updateTable (.base .skip)) (.seq cleanupPair peek)))

abbrev loop : Code := .while 16 body

/-- The input sizes only change data on stacks. This command has one fixed
family loop, one fixed mask loop and fixed finite arithmetic subprograms. -/
abbrev command : Code := .seq (copy 27 34) (.seq peek loop)

def program := compiled command 27 14

/-- The ordinary bits of a candidate's incidence word are never interpreted
as an exponential array offset. -/
def eligible (target edge : List Bool) (selected : Bool) : Bool :=
  selected && CounterPrograms.isZero
    (List.zipWith (PreprocessingBits.gate .difference) edge target)

def runTables (masks : List (List Bool)) (target : List Bool) :
    List (List Bool × List Bool) → List Bool →
      List (List Bool × List Bool) → List (List Bool × List Bool)
  | [], _, table => table
  | (edge, weight) :: family, selected :: selection, table =>
      runTables masks target family selection
        (if eligible target edge selected then updatedTable masks table edge weight else table)
  | _ :: family, [], table => runTables masks target family [] table

end Sudoku.SmallCoverDPFamilyProgram

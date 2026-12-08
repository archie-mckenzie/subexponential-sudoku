import Sudoku.OuterPreprocessingPorts
import Sudoku.ContainerCNFBatchProgram

/-!
# Physical handoff from container preprocessing to the native SAT serializer

The outer preprocessing program leaves its containers and immutable data on
fixed master stacks. The native CNF batch program is called on exactly those
stacks, using the already cleared low workspace. No copy, initialization,
formula construction, or serialization is replaced by an abstract operation.
-/

namespace Sudoku.ContainerSATBatchHandoff

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls OuterPreprocessingPorts

abbrev output : Fin 160 := 140
abbrev register : Fin 18 → Fin 40 := registers (by decide)

def stack (i : Fin 64) : Fin 160 :=
  if i = 40 then Port.output else
  if i = 42 then Port.globalMasks else
  if i = 43 then Port.universeUnary else
  if i = 44 then output else «stacks» (by decide) i

theorem register_injective : Function.Injective register := registers_injective (by decide)
theorem stack_injective : Function.Injective stack := by decide

abbrev command : Code := .call
  (ProgramLinking.liftProgram ContainerCNFBatchProgram.program register stack)

structure Ready (U : ℕ) (records containers : List (List Bool)) (a : Data) : Prop where
  core : CoreEmpty a
  containers : a.stacks Port.output = Encoding.encodeList id containers
  records : a.stacks Port.globalMasks = Encoding.encodeList id records
  universeWord : a.stacks Port.universeUnary = CompactIncidenceProgram.unary U
  output : a.stacks output = []

theorem projected (U : ℕ) (records containers : List (List Bool)) (a : Data)
    (h : Ready U records containers a) :
    projectState register stack a = ContainerCNFBatchProgram.data false false false
      (Encoding.encodeList id containers) [] (Encoding.encodeList id records)
      (CompactIncidenceProgram.unary U) [] := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    have hi : a.regs (register i) = false := h.core.2 ⟨i.val, by omega⟩
    simpa [projectState, ContainerCNFBatchProgram.data] using hi
  · funext i
    by_cases h40 : i = 40
    · subst i
      simp [projectState, stack, ContainerCNFBatchProgram.data, h.containers]
    by_cases h42 : i = 42
    · subst i
      simp [projectState, stack, ContainerCNFBatchProgram.data, h.records]
    by_cases h43 : i = 43
    · subst i
      simp [projectState, stack, ContainerCNFBatchProgram.data, h.universeWord]
    by_cases h44 : i = 44
    · subst i
      simp [projectState, stack, ContainerCNFBatchProgram.data, h.output]
    simp [projectState, stack, ContainerCNFBatchProgram.data,
      h40, h42, h43, h44, h.core.1 i]

/-- All six native leaf operations and all record-loop instructions are
executed by the concrete batch program, on the caller's actual master data. -/
theorem command_eval (U : ℕ) (records containers : List (List Bool)) (a : Data)
    (h : Ready U records containers a)
    (hw : ∀ row ∈ records, row.length = U)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    ∃ t, ∃ b : Data, Eval command t a b ∧
      t ≤ ContainerCNFBatchProgram.instructionBound U records.length containers.length ∧
      b.stacks output = ContainerCNFBatchProgram.batchWire U records containers := by
  obtain ⟨t, ht, htrace⟩ := ContainerCNFBatchProgram.program_runsIn U records containers [] hw hc
  let final := ContainerCNFBatchProgram.data false false false [] []
    (Encoding.encodeList id records) (CompactIncidenceProgram.unary U)
      (ContainerCNFBatchProgram.batchWire U records containers ++ [])
  have htrace' : Trace ContainerCNFBatchProgram.program t
      ((projectState register stack a).withPC (some ContainerCNFBatchProgram.program.entry))
      (final.withPC none) := by
    rw [projected U records containers a h]
    exact htrace
  have he := eval_call_from_state ContainerCNFBatchProgram.program register stack a
    register_injective stack_injective htrace'
  refine ⟨t, embedState register stack a final, he, ht, ?_⟩
  change (embedState register stack a final).stacks (stack 44) = _
  rw [embedState_stack register stack a final stack_injective]
  simp [final, ContainerCNFBatchProgram.data]

variable {l : ℕ}

def pipelineCommand (outer : Program 40 160 l) : Code := .seq (.call outer) command
def program (outer : Program 40 160 l) := compiled (pipelineCommand outer) outer.inputStack output

/-- Appending the native mapper creates one fixed query-to-SAT-batch program.
The first premise is the actual trace of the concrete outer preprocessor;
the second call is supplied internally by the proved native mapper. -/
theorem source_trace (outer : Program 40 160 l) (input : List Bool)
    (outerTime U : ℕ) (records containers : List (List Bool)) (before : Data)
    (houter : Trace outer outerTime (initial outer input) (before.withPC none))
    (hready : Ready U records containers before)
    (hw : ∀ row ∈ records, row.length = U)
    (hc : ∀ bits ∈ containers, bits.length = records.length) :
    ∃ t, ∃ final : Data,
      Trace (program outer) t (initial (program outer) input) (final.withPC none) ∧
      t ≤ outerTime +
        ContainerCNFBatchProgram.instructionBound U records.length containers.length + 1 ∧
      final.stacks (program outer).outputStack =
        ContainerCNFBatchProgram.batchWire U records containers := by
  have ho : Eval (.call outer) outerTime
      (StructuredProgram.ioState outer.inputStack input) before := .call _ houter
  obtain ⟨t, final, ht, hn, hw'⟩ := command_eval U records containers before hready hw hc
  exact ⟨outerTime + t + 1, final,
    compiled_halt_trace (ho.seq ht) outer.inputStack output, by omega, hw'⟩

end Sudoku.ContainerSATBatchHandoff

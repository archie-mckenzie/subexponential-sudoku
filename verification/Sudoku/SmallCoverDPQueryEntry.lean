import Sudoku.DPRecordEmitProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-!
# A physical input adapter for weighted cover-DP queries

The input has five escaped fields followed by the candidate-membership word.
The fields are the global state stream, target mask, immutable candidate
records, binary budget and binary infinity sentinel. Every field is parsed by
the existing fixed frame program and restored to forward bit order. Two
actual transfers move the unframed membership suffix without reversing it.

The prepared family machine uses 20 Boolean registers and 35 stacks. This
adapter fills its six input ports from a single raw input stack and restores
the parsing scratch stacks. The following family computation and final
budget comparison are separate programs, not assumptions made by this file.
-/

namespace Sudoku.SmallCoverDPQueryEntry

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 20 35
abbrev Code := Cmd 20 35
abbrev Stacks := Fin 35 → List Bool

/-- The context is five frames. Membership is the raw suffix, so all deletion
queries share the same immutable context prefix. -/
def context (states target family budget sentinel : List Bool) : List Bool :=
  Encoding.frame states ++ (Encoding.frame target ++ (Encoding.frame family ++
    (Encoding.frame budget ++ Encoding.frame sentinel)))

def input (states target family budget sentinel membership : List Bool) : List Bool :=
  context states target family budget sentinel ++ membership

def fieldLength (states target family budget sentinel : List Bool) : ℕ :=
  states.length + target.length + family.length + budget.length + sentinel.length

theorem input_length (states target family budget sentinel membership : List Bool) :
    (input states target family budget sentinel membership).length =
      2 * fieldLength states target family budget sentinel + membership.length + 5 := by
  simp only [input, context, List.length_append, Encoding.length_frame, fieldLength]
  omega

def parseRegs : Fin 3 → Fin 20 := Fin.castAdd 17
def parsePorts (dst : Fin 35) : Fin 4 → Fin 35 := ![0, dst, 28, 29]

abbrev parse (dst : Fin 35) : Code := .call
  (ProgramLinking.liftProgram DPRecordEmitProgram.parseFrameProgram parseRegs (parsePorts dst))

theorem parseRegs_injective : Function.Injective parseRegs := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 20 => k.val) h

theorem parsePorts_injective (dst : Fin 35)
    (hd : dst ≠ 0 ∧ dst ≠ 28 ∧ dst ≠ 29) :
    Function.Injective (parsePorts dst) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [parsePorts]

/-- One input field is physically parsed. All caller stacks except the raw
input and designated destination are preserved. -/
theorem parse_eval (dst : Fin 35) (hd : dst ≠ 0 ∧ dst ≠ 28 ∧ dst ≠ 29)
    (d : Data) (bits tail : List Bool)
    (h0 : d.stacks 0 = Encoding.frame bits ++ tail)
    (hdst : d.stacks dst = []) (h29 : d.stacks 29 = []) :
    ∃ e : Data, Eval (parse dst) (9 * bits.length + 8) d e ∧
      e.stacks = Function.update (Function.update d.stacks 0 tail) dst bits := by
  obtain ⟨e, he, hs, _⟩ := DPRecordEmitProgram.parseFrame_lifted_eval parseRegs
    (parsePorts dst) parseRegs_injective (parsePorts_injective dst hd)
    d bits tail h0 hdst h29
  exact ⟨e, he, hs⟩

abbrev move (src dst : Fin 35) : Code :=
  .call (StackRoutines.transferProgram src dst 0 1)

def moved (d : Data) (src dst : Fin 35) : Data :=
  ⟨readRegs d.regs 0 1 none,
    Function.update (Function.update d.stacks src []) dst
      ((d.stacks src).reverse ++ d.stacks dst)⟩

theorem move_eval (d : Data) (src dst : Fin 35) (hsd : src ≠ dst) :
    Eval (move src dst) (3 * (d.stacks src).length + 3) d (moved d src dst) := by
  apply Eval.call
  exact ListRegisterProgram.transfer_run src dst 0 1 hsd (by decide) d.regs d.stacks

abbrev moveMembership : Code := .seq (move 0 30) (move 30 31)

theorem moveMembership_eval (d : Data) (membership : List Bool)
    (h0 : d.stacks 0 = membership) (h30 : d.stacks 30 = []) (h31 : d.stacks 31 = []) :
    ∃ e : Data, Eval moveMembership (6 * membership.length + 6) d e ∧
      e.stacks = Function.update (Function.update d.stacks 0 []) 31 membership := by
  let middle := moved d 0 30
  let final := moved middle 30 31
  refine ⟨final, ?_, ?_⟩
  · have h := (move_eval d 0 30 (by decide)).seq
      (move_eval middle 30 31 (by decide))
    convert h using 1
    simp only [middle, moved, h0, Function.update_same, h30, List.append_nil,
      List.length_reverse]
    omega
  · funext i
    fin_cases i <;> simp [final, middle, moved, h0, h30, h31]

/-- This is one fixed command, independent of the numbers of candidates,
targets, states and bits in the context. -/
abbrev command : Code :=
  .seq (parse 25) (.seq (parse 26) (.seq (parse 27)
    (.seq (parse 32) (.seq (parse 33) moveMembership))))

def cost (states target family budget sentinel membership : List Bool) : ℕ :=
  9 * fieldLength states target family budget sentinel + 6 * membership.length + 46

/-- The six family input ports. Port 27 retains the immutable family; the
family machine copies it into its separate scan port 34. -/
def prepared (store : Stacks) (states target family budget sentinel membership : List Bool) : Stacks :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update store 0 []) 25 states)
      26 target) 27 family) 32 budget) 33 sentinel) 31 membership

def EmptyInputs (d : Data) : Prop :=
  ∀ i ∈ ([25, 26, 27, 29, 30, 31, 32, 33] : List (Fin 35)), d.stacks i = []

/-- Complete real execution of the single-stack input adapter. -/
theorem command_eval (d : Data) (states target family budget sentinel membership : List Bool)
    (hsource : d.stacks 0 = input states target family budget sentinel membership)
    (hempty : EmptyInputs d) :
    ∃ e : Data, Eval command (cost states target family budget sentinel membership) d e ∧
      e.stacks = prepared d.stacks states target family budget sentinel membership := by
  have h25 := hempty 25 (by simp)
  have h26 := hempty 26 (by simp)
  have h27 := hempty 27 (by simp)
  have h29 := hempty 29 (by simp)
  have h30 := hempty 30 (by simp)
  have h31 := hempty 31 (by simp)
  have h32 := hempty 32 (by simp)
  have h33 := hempty 33 (by simp)
  let tail₁ := Encoding.frame target ++ (Encoding.frame family ++
    (Encoding.frame budget ++ (Encoding.frame sentinel ++ membership)))
  let tail₂ := Encoding.frame family ++
    (Encoding.frame budget ++ (Encoding.frame sentinel ++ membership))
  let tail₃ := Encoding.frame budget ++ (Encoding.frame sentinel ++ membership)
  let tail₄ := Encoding.frame sentinel ++ membership
  obtain ⟨a, ha, hsa⟩ := parse_eval 25 (by decide) d states tail₁
    (by simpa [input, context, tail₁, List.append_assoc] using hsource) h25 h29
  obtain ⟨b, hb, hsb⟩ := parse_eval 26 (by decide) a target tail₂
    (by simp [hsa, tail₁, tail₂]) (by simp [hsa, h26]) (by simp [hsa, h29])
  obtain ⟨c, hc, hsc⟩ := parse_eval 27 (by decide) b family tail₃
    (by simp [hsb, tail₂, tail₃]) (by simp [hsb, hsa, h27]) (by simp [hsb, hsa, h29])
  obtain ⟨f, hf, hsf⟩ := parse_eval 32 (by decide) c budget tail₄
    (by simp [hsc, tail₃, tail₄]) (by simp [hsc, hsb, hsa, h32])
    (by simp [hsc, hsb, hsa, h29])
  obtain ⟨g, hg, hsg⟩ := parse_eval 33 (by decide) f sentinel membership
    (by simp [hsf, tail₄]) (by simp [hsf, hsc, hsb, hsa, h33])
    (by simp [hsf, hsc, hsb, hsa, h29])
  obtain ⟨e, he, hse⟩ := moveMembership_eval g membership (by simp [hsg])
    (by simp [hsg, hsf, hsc, hsb, hsa, h30])
    (by simp [hsg, hsf, hsc, hsb, hsa, h31])
  refine ⟨e, ?_, ?_⟩
  · have h := ha.seq (hb.seq (hc.seq (hf.seq (hg.seq he))))
    convert h using 1
    simp only [cost, fieldLength]
    omega
  · rw [hse, hsg, hsf, hsc, hsb, hsa]
    funext i
    fin_cases i <;> simp [prepared]

theorem cost_le_input (states target family budget sentinel membership : List Bool) :
    cost states target family budget sentinel membership ≤
      9 * ((input states target family budget sentinel membership).length + 1) := by
  rw [input_length]
  unfold cost
  omega

def program := compiled command (0 : Fin 35) 31

/-- The primitive execution bound includes every parser, reversal and the
final halt. This is the exact multiport boundary used by the family program. -/
theorem primitive_runs (d : Data) (states target family budget sentinel membership : List Bool)
    (hsource : d.stacks 0 = input states target family budget sentinel membership)
    (hempty : EmptyInputs d) :
    ∃ e : Data,
      Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
        (70 * ((input states target family budget sentinel membership).length + 1))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program
          (d.withPC (some program.entry)))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (e.withPC none)) ∧
      e.stacks = prepared d.stacks states target family budget sentinel membership := by
  obtain ⟨e, he, hs⟩ := command_eval d states target family budget sentinel membership hsource hempty
  have hb := cost_le_input states target family budget sentinel membership
  have hr : RunsIn program
      (10 * ((input states target family budget sentinel membership).length + 1))
      (d.withPC (some program.entry)) (e.withPC none) := by
    refine ⟨cost states target family budget sentinel membership + 1, by omega,
      compiled_halt_trace he (0 : Fin 35) 31⟩
  refine ⟨e, ?_, hs⟩
  simpa only [← Nat.mul_assoc, show 7 * 10 = 70 from rfl] using
    SqrtLogSpace.GuardedCompiler.primitive_execution program hr

/-- Starting from the ordinary single-input machine convention requires no
preloaded auxiliary tapes. -/
def initialData (regs : Fin 20 → Bool) (bits : List Bool) : Data :=
  ⟨regs, Function.update (fun _ => []) 0 bits⟩

def preparedData (regs : Fin 20 → Bool)
    (states target family budget sentinel membership : List Bool) : Data :=
  ⟨regs, prepared (fun _ => []) states target family budget sentinel membership⟩

theorem command_initial (regs : Fin 20 → Bool)
    (states target family budget sentinel membership : List Bool) :
    ∃ regs', Eval command (cost states target family budget sentinel membership)
      (initialData regs (input states target family budget sentinel membership))
      (preparedData regs' states target family budget sentinel membership) := by
  let d := initialData regs (input states target family budget sentinel membership)
  obtain ⟨e, he, hs⟩ := command_eval d states target family budget sentinel membership rfl (by
    intro i hi
    have hne : i ≠ 0 := by
      intro h
      subst i
      simp at hi
    simp [d, initialData, hne])
  refine ⟨e.regs, ?_⟩
  have heq : e = preparedData e.regs states target family budget sentinel membership := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · rw [hs]
      funext i
      fin_cases i <;> simp [preparedData, prepared, d, initialData]
  rw [heq] at he
  exact he

/-- A standard single-tape machine start reaches the fully populated query
state; callers need not supply six independently prepared inputs. -/
theorem program_initial_runs (states target family budget sentinel membership : List Bool) :
    ∃ regs', RunsIn program
      (10 * ((input states target family budget sentinel membership).length + 1))
      (BitProgram.initial program (input states target family budget sentinel membership))
      ((preparedData regs' states target family budget sentinel membership).withPC none) := by
  obtain ⟨regs', he⟩ := command_initial (fun _ => false)
    states target family budget sentinel membership
  have hb := cost_le_input states target family budget sentinel membership
  refine ⟨regs', cost states target family budget sentinel membership + 1, by omega, ?_⟩
  have ht := compiled_halt_trace he (0 : Fin 35) 31
  have hinput : program.inputStack = 0 := rfl
  have hstart :
      (initialData (fun _ => false) (input states target family budget sentinel membership)).withPC
        (some program.entry) =
      BitProgram.initial program (input states target family budget sentinel membership) := by
    apply congrArg (fun store => BitProgram.Cfg.mk (some program.entry) (fun _ => false) store)
    funext i
    simp [initialData, BitProgram.initial, Function.update_apply, hinput]
  change Trace program _
    ((initialData (fun _ => false) (input states target family budget sentinel membership)).withPC
      (some program.entry)) _ at ht
  rw [hstart] at ht
  exact ht

end Sudoku.SmallCoverDPQueryEntry

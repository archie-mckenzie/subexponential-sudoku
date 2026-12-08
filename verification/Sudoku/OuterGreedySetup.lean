import Sudoku.OuterPreprocessingPorts
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-!
# Fixed preparation of the greedy core's input fields

The seven source/destination pairs below are literal program syntax. Every
word is physically copied, and the unary-ell delimiter is removed by one
actual pop. Runtime dimensions never determine the instruction table.
-/

namespace Sudoku.OuterGreedySetup

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts

abbrev Pair := Fin 160 × Fin 160

def fields : List Pair := [(70,42),(74,43),(64,44),(76,45),(87,46),(137,48),(133,51)]

private def copies : List Pair → Code
  | [] => .base .skip
  | (src,dst) :: pairs => .seq (copy src dst) (copies pairs)

private def copied : List Pair → Data → Data
  | [], a => a
  | (src,dst) :: pairs, a =>
      copied pairs (RecoveryProgramStack.copyState src dst Reg.value Reg.present a)

private def copyTime : List Pair → Data → ℕ
  | [], _ => 0
  | (src,dst) :: pairs, a =>
      7 * (a.stacks src).length + 5 +
        copyTime pairs (RecoveryProgramStack.copyState src dst Reg.value Reg.present a)

private theorem copies_eval (pairs : List Pair) (a : Data)
    (hvalid : ∀ pair ∈ pairs, pair.1 ≠ pair.2 ∧
      pair.1 ≠ Port.temporary ∧ Port.temporary ≠ pair.2)
    (htmp : a.stacks Port.temporary = []) :
    Eval (copies pairs) (copyTime pairs a) a (copied pairs a) := by
  induction pairs generalizing a with
  | nil => exact .base (.skip a)
  | cons pair pairs ih =>
    obtain ⟨hsd,hst,htd⟩ := hvalid pair List.mem_cons_self
    let b := RecoveryProgramStack.copyState pair.1 pair.2 Reg.value Reg.present a
    have hb : b.stacks Port.temporary = [] := by
      simp [b, RecoveryProgramStack.copyState, StackRoutines.copyStacks, htd, htmp]
    exact (RecoveryProgramStack.copy_eval pair.1 pair.2 Port.temporary Reg.value Reg.present
      hsd hst htd (by decide) a htmp).seq
      (ih b (fun q hq => hvalid q (List.mem_cons_of_mem _ hq)) hb)

def sourceSum (a : Data) : ℕ :=
  (a.stacks 70).length + (a.stacks 74).length + (a.stacks 64).length +
    (a.stacks 76).length + (a.stacks 87).length + (a.stacks 137).length +
    (a.stacks 133).length

abbrev popEll : Code := .base (.atom (.pop 46 Reg.value Reg.present))

abbrev command : Code := .seq (copies fields) popEll

def result (a : Data) : Data :=
  (StructuredProgram.Atom.pop 46 Reg.value Reg.present).eval (copied fields a)

@[simp] private theorem copy_stack_frame (src dst j : Fin 160) (a : Data)
    (h : j ≠ dst) :
    (RecoveryProgramStack.copyState src dst Reg.value Reg.present a).stacks j = a.stacks j := by
  simp [RecoveryProgramStack.copyState, StackRoutines.copyStacks, h]

theorem command_eval (a : Data) (_ha : CoreEmpty a)
    (htmp : a.stacks Port.temporary = []) :
    Eval command (7 * sourceSum a + 36) a (result a) := by
  have hc := copies_eval fields a (by simp [fields, Port.temporary]) htmp
  have hp : Eval popEll 1 (copied fields a) (result a) := .base (.atom _ _)
  have ht : copyTime fields a + 1 = 7 * sourceSum a + 36 := by
    simp [fields, copyTime, sourceSum]
    <;> omega
  simpa only [ht] using hc.seq hp

def stackResult (a : Data) : Fin 160 → Word :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update a.stacks 42 (a.stacks 70))
      43 (a.stacks 74)) 44 (a.stacks 64)) 45 (a.stacks 76))
      46 (a.stacks 87).tail) 48 (a.stacks 137)) 51 (a.stacks 133)

theorem result_stacks (a : Data) (ha : CoreEmpty a) :
    (result a).stacks = stackResult a := by
  have h42 : a.stacks 42 = [] := ha.1 42
  have h43 : a.stacks 43 = [] := ha.1 43
  have h44 : a.stacks 44 = [] := ha.1 44
  have h45 : a.stacks 45 = [] := ha.1 45
  have h46 : a.stacks 46 = [] := ha.1 46
  have h48 : a.stacks 48 = [] := ha.1 48
  have h51 : a.stacks 51 = [] := ha.1 51
  funext j
  by_cases h42j : j = 42 <;> by_cases h43j : j = 43 <;> by_cases h44j : j = 44 <;>
    by_cases h45j : j = 45 <;> by_cases h46j : j = 46 <;> by_cases h48j : j = 48 <;>
    by_cases h51j : j = 51 <;> subst_vars <;>
    simp_all [result, fields, copied, RecoveryProgramStack.copyState,
      StackRoutines.copyStacks, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr, stackResult]

theorem result_stack_frame (a : Data) (ha : CoreEmpty a) (j : Fin 160)
    (hj : j ∉ ([42,43,44,45,46,48,51] : List (Fin 160))) :
    (result a).stacks j = a.stacks j := by
  rw [result_stacks a ha]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp [stackResult, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
    hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2]

theorem result_register_frame (a : Data) (j : Fin 40)
    (hjv : j ≠ Reg.value) (hjp : j ≠ Reg.present) :
    (result a).regs j = a.regs j := by
  simp [result, fields, copied, RecoveryProgramStack.copyState,
    StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
    StructuredProgram.State.ofCfg, StructuredProgram.State.withPC, execInstr,
    readRegs, hjv, hjp]

theorem result_core_registers (a : Data) (ha : CoreEmpty a) (i : Fin 32) :
    (result a).regs (registers (by decide) i) = false := by
  have hv : registers (by decide) i ≠ Reg.value := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 36 at he
    omega
  have hp : registers (by decide) i ≠ Reg.present := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 37 at he
    omega
  exact (result_register_frame a _ hv hp).trans (ha.2 i)

private def coreWords (a : Data) : Fin 64 → Word :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (fun _ => []) 42 (a.stacks 70))
      43 (a.stacks 74)) 44 (a.stacks 64)) 45 (a.stacks 76))
      46 (a.stacks 87).tail) 48 (a.stacks 137)) 51 (a.stacks 133)

theorem result_core_words (a : Data) (ha : CoreEmpty a) :
    (fun i : Fin 64 => (result a).stacks («stacks» (by decide) i)) = coreWords a := by
  funext i
  rw [result_stacks a ha]
  have hn : a.stacks («stacks» (by decide) i) = [] := ha.1 i
  simp only [stackResult, coreWords, Function.update_apply]
  have he (j : Fin 64) : «stacks» (by decide) i = «stacks» (by decide) j ↔ i = j :=
    (stacks_injective (by decide)).eq_iff
  simpa only [show (42 : Fin 160) = «stacks» (by decide) (42 : Fin 64) from rfl,
    show (43 : Fin 160) = «stacks» (by decide) (43 : Fin 64) from rfl,
    show (44 : Fin 160) = «stacks» (by decide) (44 : Fin 64) from rfl,
    show (45 : Fin 160) = «stacks» (by decide) (45 : Fin 64) from rfl,
    show (46 : Fin 160) = «stacks» (by decide) (46 : Fin 64) from rfl,
    show (48 : Fin 160) = «stacks» (by decide) (48 : Fin 64) from rfl,
    show (51 : Fin 160) = «stacks» (by decide) (51 : Fin 64) from rfl, he, hn]

theorem result_core_bits (a : Data) (ha : CoreEmpty a) :
    stackBits (fun i : Fin 64 => (result a).stacks («stacks» (by decide) i)) =
      (a.stacks 70).length + (a.stacks 74).length + (a.stacks 64).length +
        (a.stacks 76).length + (a.stacks 87).tail.length + (a.stacks 137).length +
        (a.stacks 133).length := by
  rw [result_core_words a ha]
  simp [coreWords, stackBits, Fin.sum_univ_succ]
  <;> omega

theorem result_core_bits_le (a : Data) (ha : CoreEmpty a) :
    stackBits (fun i : Fin 64 => (result a).stacks («stacks» (by decide) i)) ≤ sourceSum a := by
  rw [result_core_bits a ha]
  have h : (a.stacks 87).tail.length ≤ (a.stacks 87).length := by
    simp only [List.length_tail]
    exact Nat.sub_le _ _
  unfold sourceSum
  omega

end Sudoku.OuterGreedySetup

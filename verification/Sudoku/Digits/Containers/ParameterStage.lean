import Sudoku.Digits.Containers.UnarySpec
import Sudoku.OuterParameterStage

/-! Run a fixed schedule on the parsed binary requirement count. After the call, the
existing size guard reads the computed words and clears its low workspace. -/

namespace Sudoku.Frontier.RawParameterStage

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open OuterPreprocessingPorts OuterParameterStage

variable {l : ℕ} {ell degree : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

def Source (p : Program 8 25 l) (ell degree : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ input : Word,
    let n := BinaryArithmetic.toNat input
    ∃ d : ParameterPreparationProgram.Data,
      RunsIn p (T n input.length) (initial p input) (d.withPC none) ∧
      RawUnary.Result n (ell n) (degree n) d

abbrev parameters (p : Program 8 25 l) : Code :=
  .seq (copy Port.size 64) (.call (ProgramLinking.liftProgram p register parameterStacks))

abbrev command (p : Program 8 25 l) : Code := .seq (parameters p) OuterParameterStage.guard

def storage (T : ℕ → ℕ → ℕ) (n L : ℕ) : ℕ := L + T n L

def bound (T : ℕ → ℕ → ℕ) (n L : ℕ) : ℕ := 32 * (L + T n L + 10)

structure Result (ell degree : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (a b : Data) (d : ParameterPreparationProgram.Data) : Prop where
  parameters : let n := BinaryArithmetic.toNat (a.stacks Port.size)
               RawUnary.Result n (ell n) (degree n) d
  bank : ∀ i, b.stacks (parameterStacks i) = d.stacks i
  storage : stackBits d.stacks ≤ (a.stacks Port.size).length +
    T (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length
  core : CoreEmpty b
  large : b.regs Reg.large = decide
    (4 * ell (BinaryArithmetic.toNat (a.stacks Port.size)) ≤
      BinaryArithmetic.toNat (a.stacks Port.size))
  highStacks : ∀ j, 89 ≤ j.val → b.stacks j = a.stacks j

private theorem parameters_eval (p : Program 8 25 l) (hport : p.inputStack = 0)
    (hsrc : Source p ell degree T) (a : Data) (ha : Ready a) :
    ∃ t : ℕ, ∃ d : ParameterPreparationProgram.Data,
      Eval (parameters p) t a (parameterState a d) ∧
      t ≤ 7 * (a.stacks Port.size).length + 5 +
        T (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length ∧
      (let n := BinaryArithmetic.toNat (a.stacks Port.size)
       RawUnary.Result n (ell n) (degree n) d) ∧
      stackBits d.stacks ≤ (a.stacks Port.size).length +
        T (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length := by
  let c := copied Port.size 64 a
  obtain ⟨d, ⟨t, ht, htrace⟩, hd⟩ :=
    hsrc (a.stacks Port.size)
  have hproject : projectState register parameterStacks c =
      StructuredProgram.ioState (0 : Fin 25) (a.stacks Port.size) := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      have hv : register i ≠ Reg.value := by
        intro h; have hv := congrArg Fin.val h
        change i.val = 36 at hv
        omega
      have hp : register i ≠ Reg.present := by
        intro h; have hp := congrArg Fin.val h
        change i.val = 37 at hp
        omega
      change (copied Port.size 64 a).regs (register i) = false
      rw [copied_register _ _ _ _ hv hp]
      exact ha.core.2 ⟨i.val, by omega⟩
    · funext i
      change c.stacks (parameterStacks i) = if i = 0 then a.stacks Port.size else []
      have hi : parameterStacks i = (64 : Fin 160) ↔ i = 0 := by
        constructor
        · intro h
          apply Fin.ext
          have hv := congrArg Fin.val h
          change 64 + i.val = 64 at hv
          omega
        · rintro rfl; rfl
      have h64 : a.stacks (64 : Fin 160) = [] := ha.parameter 0
      simp [c, copied_stack, hi, h64, ha.parameter i]
  have ht' : Trace p t
      ((projectState register parameterStacks c).withPC
        (some p.entry)) (d.withPC none) := by
    rw [hproject, ← hport]
    exact htrace
  have hp := eval_call_from_state p
    register parameterStacks c (registers_injective (by decide))
    parameterStacks_injective ht'
  have hc := copy_eval Port.size 64 a (by decide) (by decide) (by decide) ha.temporary
  have hbits := trace_dataBits p htrace
  rw [initial_dataBits] at hbits
  have hbits' : stackBits d.stacks ≤ (a.stacks Port.size).length + t := by
    simpa only [dataBits, StructuredProgram.State.withPC] using hbits
  exact ⟨7 * (a.stacks Port.size).length + 5 + t, d, hc.seq hp,
    Nat.add_le_add_left ht _, hd, hbits'.trans (Nat.add_le_add_left ht _)⟩


theorem command_eval (p : Program 8 25 l) (hport : p.inputStack = 0)
    (hsrc : Source p ell degree T) (a : Data) (ha : Ready a) :
    ∃ t : ℕ, ∃ b : Data, ∃ d : ParameterPreparationProgram.Data,
      Eval (command p) t a b ∧
      t ≤ bound T (BinaryArithmetic.toNat (a.stacks Port.size)) (a.stacks Port.size).length ∧
      Result ell degree T a b d := by
  obtain ⟨tp, d, hp, htp, hd, hstorage⟩ := parameters_eval p hport hsrc a ha
  have hcore : ∀ i : Fin 64,
      (parameterState a d).stacks («stacks» (by decide) i) = [] := by
    intro i
    rw [parameterState_low a d _ i.isLt]
    exact ha.core.1 i
  have htmp : (parameterState a d).stacks Port.temporary = [] := by
    rw [parameterState_high a d _ (by decide)]
    exact ha.temporary
  obtain ⟨tg, rf, hg, htg, hrf⟩ := guard_eval (parameterState a d) hcore htmp
  have h64 : (parameterState a d).stacks 64 = d.stacks 0 :=
    parameterState_stack a d 0
  have h76 : (parameterState a d).stacks 76 = d.stacks 12 :=
    parameterState_stack a d 12
  have hwidth (i : Fin 25) : (d.stacks i).length ≤ stackBits d.stacks :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((d.stacks j).length)) (Finset.mem_univ i)
  refine ⟨tp + tg, guarded (parameterState a d) rf, d, hp.seq hg, ?_, ?_⟩
  · rw [h64, h76] at htg
    have hx := hwidth 0
    have hy := hwidth 12
    have hm := max_le hx hy
    unfold bound
    omega
  · refine ⟨hd, ?_, hstorage, guarded_core (parameterState a d) rf, ?_, ?_⟩
    · intro i
      exact (guarded_stack (parameterState a d) rf (parameterStacks i)
        (by change 64 ≤ 64 + i.val; omega)).trans (parameterState_stack a d i)
    · rw [guarded_large (parameterState a d) rf, hrf, h64, h76, hd.size, hd.binaryQuota]
    · intro j hj
      exact (guarded_stack (parameterState a d) rf j (by omega)).trans
        (parameterState_high a d j hj)

end Sudoku.Frontier.RawParameterStage

import Sudoku.ParameterScheduleProgram

/-! A clean 16-stack arithmetic call in the schedule's 22-stack bank.
The source at port 2 is copied before the call. Only port 3 changes. -/
namespace Sudoku.Frontier.ParamBankEmbed

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open BinaryArithmetic (toNat)

abbrev Data := State 8 22

structure ScaleSource (value : ℕ → ℕ) (outputFactor : ℕ) where
  labels : ℕ
  program : Program 8 16 labels
  inputPort : program.inputStack = 0
  outputPort : program.outputStack = 2
  C : ℕ
  D : ℕ
  run : ∀ xs : List Bool, ∃ word,
    toNat word = value (toNat xs) ∧
    word.length ≤ outputFactor*(xs.length+1) ∧
    RunsIn program (C*(xs.length+2)^D) (initial program xs) (terminal program word)

def slots : Fin 16 ↪ Fin 22 where
  toFun := ![4,5,3,6,7,8,9,10,11,12,13,14,15,16,17,18]
  inj' := by decide

private theorem slot_high (i : Fin 16) : 3 ≤ (slots i).val := by
  revert i; decide

def command {value : ℕ → ℕ} {outputFactor : ℕ}
    (s : ScaleSource value outputFactor) : Cmd 8 22 :=
  .seq (ArithmeticCalls.copyAt 2 4 19)
    (.seq RegisterResetProgram.all (.call (ProgramLinking.liftProgram s.program id slots)))

theorem command_eval {value : ℕ → ℕ} {outputFactor : ℕ}
    (s : ScaleSource value outputFactor) (d : Data)
    (h : ∀ i : Fin 22, 3 ≤ i.val → d.stacks i = []) :
    ∃ t rf word, Eval (command s) t d ⟨rf, Function.update d.stacks 3 word⟩ ∧
      toNat word = value (toNat (d.stacks 2)) ∧
      word.length ≤ outputFactor*((d.stacks 2).length+1) ∧
      t ≤ (s.C+32)*((d.stacks 2).length+16)^(s.D+2) := by
  let xs := d.stacks 2
  obtain ⟨word, hv, hl, t, ht, hr⟩ := s.run xs
  let a := ArithmeticCalls.afterCopy 2 4 d
  let b := RegisterResetProgram.zeroed a
  let e : Data := ⟨fun _ => false, Function.update d.stacks 3 word⟩
  have hcopy := ArithmeticCalls.copyAt_eval (2 : Fin 22) 4 19 d
    (by decide) (by decide) (by decide) (h 4 (by decide)) (h 19 (by decide))
  have h0 : slots 0 = 4 := rfl
  have h2 : slots 2 = 3 := rfl
  have hin : embedState id slots b (StructuredProgram.ioState s.program.inputStack xs) = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id slots.injective
    · intro i; rfl
    · intro i hi; exact (hi ⟨i,rfl⟩).elim
    · intro i
      rw [s.inputPort]
      by_cases hi : i = 0
      · subst i; simp [b,a,ArithmeticCalls.afterCopy,h0,xs]
      · have hx : slots i ≠ 4 := fun hh => hi (slots.injective (hh.trans h0.symm))
        simp [hi,b,a,ArithmeticCalls.afterCopy,hx,h _ (slot_high i)]
    · intros; rfl
  have hout : embedState id slots b (StructuredProgram.ioState s.program.outputStack word) = e := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id slots.injective
    · intro i; rfl
    · intro i hi; exact (hi ⟨i,rfl⟩).elim
    · intro i
      rw [s.outputPort]
      by_cases hi : i = 2
      · subst i; simp [e,h2]
      · have hx : slots i ≠ 3 := fun hh => hi (slots.injective (hh.trans h2.symm))
        simp [hi,e,hx,h _ (slot_high i)]
    · intro i hi
      have h4 : i ≠ 4 := fun he => hi ⟨0, h0.trans he.symm⟩
      have h3 : i ≠ 3 := fun he => hi ⟨2, h2.trans he.symm⟩
      simp [a,b,e,ArithmeticCalls.afterCopy,h3,h4]
  have hc := eval_call_lifted s.program id slots b Function.injective_id slots.injective
    (a := StructuredProgram.ioState s.program.inputStack xs)
    (b := StructuredProgram.ioState s.program.outputStack word) hr
  rw [hin,hout] at hc
  refine ⟨_,_,_, hcopy.seq ((RegisterResetProgram.all_eval a).seq hc), hv,hl,?_⟩
  let B := xs.length+16
  have hp : 1 ≤ B := by dsimp [B]; omega
  have hle : xs.length+2 ≤ B := by dsimp [B]; omega
  have hi : xs.length ≤ B := by dsimp [B]; omega
  have ht' : t ≤ s.C * B^(s.D+2) := ht.trans <| Nat.mul_le_mul_left _ <|
    (Nat.pow_le_pow_left hle _).trans (Nat.pow_le_pow_right hp (by omega))
  have hb : B ≤ B^(s.D+2) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hp (show 1 ≤ s.D+2 by omega))
  change 7 * xs.length + 5 + (8 + t) ≤ (s.C + 32) * B^(s.D+2)
  rw [Nat.add_mul]
  omega

end Sudoku.Frontier.ParamBankEmbed

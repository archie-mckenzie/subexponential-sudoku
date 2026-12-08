import OAI.Algorithms.SubexponentialSAT.BinaryPrograms

/-! Fixed native extraction of the block-width field from a Sudoku input. -/

namespace Sudoku.SudokuHeaderProgram

open OAI.Algorithms.SubexponentialSAT

abbrev Regs := Fin 2 → Bool
abbrev Config := BitProgram.Cfg 2 2 5

def program : BitProgram.Program 2 2 5 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 0 0 1 1
    | 1 => .branch 1 2 4
    | 2 => .branch 0 3 4
    | 3 => .push 1 0 0
    | _ => .halt

def stackState (source target : List Bool) : Fin 2 → List Bool := ![source, target]

@[simp] theorem stackState_zero (source target : List Bool) : stackState source target 0 = source := rfl
@[simp] theorem stackState_one (source target : List Bool) : stackState source target 1 = target := rfl

def cfg (pc : Option (Fin 5)) (r : Regs) (source target : List Bool) : Config :=
  ⟨pc, r, stackState source target⟩

@[simp] theorem update_source (source target next : List Bool) :
    Function.update (stackState source target) 0 next = stackState next target := by
  funext i
  fin_cases i <;> simp [stackState]

@[simp] theorem update_target (source target next : List Bool) :
    Function.update (stackState source target) 1 next = stackState source next := by
  funext i
  fin_cases i <;> simp [stackState]

theorem round (r : Regs) (source target : List Bool) :
    BitProgram.Trace program 4 (cfg (some 0) r (true :: source) target)
      (cfg (some 0) (BitProgram.readRegs r 0 1 (some true)) source (true :: target)) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, BitProgram.readRegs]

theorem finish (r : Regs) (source target : List Bool) :
    BitProgram.Trace program 4 (cfg (some 0) r (false :: source) target)
      (cfg none (BitProgram.readRegs r 0 1 (some false)) source target) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, BitProgram.step, BitProgram.execInstr,
    program, cfg, BitProgram.readRegs]

/-- Each unary bit is read and physically pushed onto the width counter. -/
theorem run (b : ℕ) (r : Regs) (suffix target : List Bool) :
    ∃ rf : Regs, BitProgram.Trace program (4 * b + 4)
      (cfg (some 0) r (Encoding.encodeNat b ++ suffix) target)
      (cfg none rf suffix (List.replicate b true ++ target)) := by
  induction b generalizing r target with
  | zero =>
    exact ⟨BitProgram.readRegs r 0 1 (some false), by
      simpa [Encoding.encodeNat] using finish r suffix target⟩
  | succ b ih =>
    obtain ⟨rf, hr⟩ := ih (BitProgram.readRegs r 0 1 (some true)) (true :: target)
    have ht := (round r (Encoding.encodeNat b ++ suffix) target).trans hr
    have hinput : Encoding.encodeNat (b + 1) ++ suffix =
        true :: (Encoding.encodeNat b ++ suffix) := by
      simp [Encoding.encodeNat, List.replicate_succ]
    have houtput : List.replicate (b + 1) true ++ target =
        List.replicate b true ++ (true :: target) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    refine ⟨rf, ?_⟩
    simpa only [show 4 * (b + 1) + 4 = 4 + (4 * b + 4) by omega,
      hinput, houtput] using ht

theorem primitive_run (b : ℕ) (r : Regs) (suffix target : List Bool) :
    ∃ rf : Regs, Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (4 * b + 4))
      (BitProgram.primitiveCfg program
        (cfg (some 0) r (Encoding.encodeNat b ++ suffix) target))
      (BitProgram.primitiveCfg program
        (cfg none rf suffix (List.replicate b true ++ target))) := by
  obtain ⟨rf, hr⟩ := run b r suffix target
  exact ⟨rf, BitProgram.primitive_trace program hr⟩

end Sudoku.SudokuHeaderProgram

import OAI.Algorithms.SubexponentialSAT.SubexpParameterProgram

/-! Relocating a clean word transducer preserves its initial and terminal
boundaries, with unused registers false and unused stacks empty. -/
namespace Sudoku.Frontier.DigitParamScale

open OAI.Algorithms.SubexponentialSAT BitProgram ProgramLinking

private theorem extend_word {s S : ℕ} (port : Fin s ↪ Fin S) (i : Fin s) (xs : List Bool) :
    Function.extend port (fun j => if j = i then xs else []) (fun _ => []) =
      fun j => if j = port i then xs else [] := by
  funext j
  by_cases h : ∃ b, port b = j
  · obtain ⟨b, rfl⟩ := h
    rw [port.injective.extend_apply]
    simp [port.injective.eq_iff]
  · have hn : j ≠ port i := fun eq => h ⟨i, eq.symm⟩
    simp [Function.extend_apply' _ _ _ h, hn]

theorem lift_clean {r s R S l t : ℕ} (p : Program r s l)
    (regs : Fin r ↪ Fin R) (ports : Fin s ↪ Fin S) {xs ys : List Bool}
    (h : RunsIn p t (initial p xs) (terminal p ys)) :
    RunsIn (liftProgram p regs ports) t
      (initial (liftProgram p regs ports) xs) (terminal (liftProgram p regs ports) ys) := by
  let frame : Cfg R S l := ⟨none, fun _ => false, fun _ => []⟩
  have ht := liftProgram_runsIn p regs ports frame regs.injective ports.injective h
  simpa only [embedCfg, initial, terminal, frame, relocatePc, id_eq,
    Function.extend_const, extend_word, liftProgram] using ht

end Sudoku.Frontier.DigitParamScale

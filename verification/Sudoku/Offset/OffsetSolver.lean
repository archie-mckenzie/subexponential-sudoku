import Sudoku.Offset.OffsetExecute
import Sudoku.Offset.OffsetSeedSolver
import Sudoku.Offset.OffsetOutput

/-! Unrestricted Sudoku on one fixed primitive machine. The input contains
only the board. The successful output contains every cell of the solution.
The maximum is over exact terminal traces on all boards of the given side. -/
namespace Sudoku.Frontier.Offset
open Filter Asymptotics OAI.Algorithms.SubexponentialSAT InputIndices
open MachineSolverComparison (worst)

open OffsetBackend (machine output)
set_option maxRecDepth 4096

theorem verified : OffsetBackend.Verified := Seed.solver @Runner.evaluate

theorem primitive : OffsetModuli.Primitive := by
  obtain ⟨p,_,time,h,upper,strict⟩ := verified
  exact ⟨machine p,output p,time,h,upper,strict⟩

/-- The machine contains the same guard and fallback whose runs are
certified on all masks. Its time is measured on raw boards, with parsing,
sparse record generation, every recovery query and the terminal output. -/
theorem solver_with_cutoff :
    ∃ p : Programs, p.Correct ∧
      (let M := machine p
       let out := output p
       ∃ time : ∀ b, Board b → ℕ,
         (∀ b (B : Board b), ∃ c : M.Cfg,
           Computation.Trace M.step (time b B) (M.init (boardWire B)) c ∧ M.step c = none ∧
           ((c.state = .inl false ∧ c.tapes out = Turing.Tape.mk₁ [some false] ∧
               ¬ ∃ f : Completion b, IsSolution B f) ∨
             ∃ f : Completion b, IsSolution B f ∧ c.state = .inl true ∧
               c.tapes out = Turing.Tape.mk₁ ((true :: SimplexSearchWire.mask f).map some))) ∧
         ((fun b => Real.log ((worst time b : ℝ) + 1)) =O[atTop] SimplexRate.target) ∧
         ((fun b => Real.log ((worst time b : ℝ) + 1)) =o[atTop]
           (fun b => CSPRate.exponent (4*b^4)))) := by
  obtain ⟨p,hp,time,h,upper,strict⟩ := verified
  refine ⟨p,hp,time,?_,upper,strict⟩
  intro b B
  obtain ⟨c,tr,reply⟩ := h b B
  refine ⟨c,tr,?_⟩
  rcases reply with no | ⟨w,hs,ht,hw⟩
  · exact ⟨Computation.PrimitiveMachine.terminal_step no.1, Or.inl no⟩
  · obtain ⟨f,hf,rfl⟩ := (output_iff B w).mp hw
    exact ⟨Computation.PrimitiveMachine.terminal_step hs, Or.inr ⟨f,hf,hs,ht⟩⟩

/-- No supplied catalogue, promise, oracle, time bound or program. -/
theorem solver :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ time : ∀ b, Board b → ℕ,
      (∀ b (B : Board b), ∃ c : M.Cfg,
        Computation.Trace M.step (time b B) (M.init (boardWire B)) c ∧ M.step c = none ∧
        ((c.state = .inl false ∧ c.tapes out = Turing.Tape.mk₁ [some false] ∧
            ¬ ∃ f : Completion b, IsSolution B f) ∨
          ∃ f : Completion b, IsSolution B f ∧ c.state = .inl true ∧
            c.tapes out = Turing.Tape.mk₁ ((true :: SimplexSearchWire.mask f).map some))) ∧
      ((fun b => Real.log ((worst time b : ℝ) + 1)) =O[atTop] SimplexRate.target) ∧
      ((fun b => Real.log ((worst time b : ℝ) + 1)) =o[atTop]
        (fun b => CSPRate.exponent (4*b^4))) := by
  obtain ⟨p,_,h⟩ := solver_with_cutoff
  exact ⟨machine p,output p,h⟩

end Sudoku.Frontier.Offset

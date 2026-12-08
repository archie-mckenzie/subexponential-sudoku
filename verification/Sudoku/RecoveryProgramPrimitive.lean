import Sudoku.RecoveryProgramEntry
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler

/-!
# Primitive recovery with a physical solution word

The guarded Boolean-stack compiler places the entire output word on a raw
Boolean tape. Thus this endpoint returns the recovered membership mask itself,
and includes the compiler's seven-to-one instruction simulation in its bound.
-/

namespace Sudoku.RecoveryProgramPrimitive

open OAI.Algorithms.SubexponentialSAT
open BitProgram RecoveryProgram RecoveryProgramEntry

variable {r s l : ℕ}

noncomputable abbrev machine (p : Program r s l) : Computation.PrimitiveMachine :=
  SqrtLogSpace.GuardedCompiler.primitive (RecoveryProgramEntry.program p)

def runtime (p : Program r s l) (ctx : List Bool) (m T : ℕ) : ℕ :=
  7 * (sourceBound p ctx m T + 1)

theorem outputWire_head (backend : List Bool → Bool) (mask : List Bool) :
    (RecoveryProgramSemantics.outputWire backend mask).head?.getD false = backend mask := by
  cases h : backend mask <;> simp [RecoveryProgramSemantics.outputWire, h]

/-- One fixed primitive machine, with the complete recovered word on its
designated output tape and every source instruction included in the bound. -/
theorem word_execution (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T : ℕ)
    (hsource : SourceContract p ctx backend mask.length T) :
    ∃ c : (machine p).Cfg,
      Computation.RunsIn (machine p).step (runtime p ctx mask.length T)
        ((machine p).init (inputWord ctx mask)) c ∧
      c.state = .inl (backend mask) ∧
      c.tapes (output s) =
        Turing.Tape.mk₁ ((RecoveryProgramSemantics.outputWire backend mask).map some) := by
  obtain ⟨n, b, ht, hn, hout⟩ := source_trace p ctx mask backend T hsource
  have hr : BitProgram.RunsIn (RecoveryProgramEntry.program p)
      (sourceBound p ctx mask.length T + 1)
      (initial (RecoveryProgramEntry.program p) (inputWord ctx mask)) (b.withPC none) :=
    ⟨n, hn, ht⟩
  obtain ⟨c, hc, hs, ho⟩ := SqrtLogSpace.GuardedCompiler.primitive_word_execution
    (RecoveryProgramEntry.program p) hr rfl hout
  rw [outputWire_head] at hs
  exact ⟨c, hc, hs, ho⟩

open RecoveryProgramMask in
/-- Successful primitive execution writes an actual bounded cover mask;
the semantic premise is required only on subfamilies of the original input. -/
theorem recovers (p : Program r s l) (ctx mask result : List Bool)
    (backend : List Bool → Bool) (T budget : ℕ) (Covers : Finset ℕ → Prop)
    (hsource : SourceContract p ctx backend mask.length T)
    (hcorrect : ∀ available ⊆ selected mask,
      backend (maskOf mask.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (hresult : RecoveryProgramSemantics.solve backend mask = some result) :
    ∃ c : (machine p).Cfg,
      Computation.RunsIn (machine p).step (runtime p ctx mask.length T)
        ((machine p).init (inputWord ctx mask)) c ∧
      c.state = .inl true ∧
      c.tapes (output s) = Turing.Tape.mk₁ ((true :: result).map some) ∧
      selected result ⊆ selected mask ∧ (selected result).card ≤ budget ∧
      Covers (selected result) := by
  obtain ⟨c, hc, hs, ho⟩ := word_execution p ctx mask backend T hsource
  rw [RecoveryProgramSemantics.outputWire_of_some backend mask result hresult] at ho
  have hb : backend mask = true := by
    simp only [RecoveryProgramSemantics.solve] at hresult
    split at hresult
    · assumption
    · simp at hresult
  rw [hb] at hs
  exact ⟨c, hc, hs, ho,
    RecoveryProgramSemantics.solve_some_correct backend mask result budget Covers hcorrect hresult⟩

open RecoveryProgramMask in
theorem rejects (p : Program r s l) (ctx mask : List Bool)
    (backend : List Bool → Bool) (T budget : ℕ) (Covers : Finset ℕ → Prop)
    (hsource : SourceContract p ctx backend mask.length T)
    (hcorrect : ∀ available ⊆ selected mask,
      backend (maskOf mask.length available) = true ↔
        ∃ chosen ⊆ available, chosen.card ≤ budget ∧ Covers chosen)
    (hresult : RecoveryProgramSemantics.solve backend mask = none) :
    ∃ c : (machine p).Cfg,
      Computation.RunsIn (machine p).step (runtime p ctx mask.length T)
        ((machine p).init (inputWord ctx mask)) c ∧
      c.state = .inl false ∧ c.tapes (output s) = Turing.Tape.mk₁ [some false] ∧
      ¬ ∃ chosen ⊆ selected mask, chosen.card ≤ budget ∧ Covers chosen := by
  obtain ⟨c, hc, hs, ho⟩ := word_execution p ctx mask backend T hsource
  rw [RecoveryProgramSemantics.outputWire_of_none backend mask hresult] at ho
  have hb : backend mask = false := by
    cases h : backend mask
    · rfl
    · simp [RecoveryProgramSemantics.solve, h] at hresult
  rw [hb] at hs
  exact ⟨c, hc, hs, ho,
    (RecoveryProgramSemantics.solve_none_iff backend mask budget Covers hcorrect).mp hresult⟩

/-- The finite machine and output port are chosen before any board context,
candidate count, mask, source bound, or actual execution certificate. -/
theorem fixed_machine (p : Program r s l) :
    ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount,
      ∀ (ctx mask : List Bool) (backend : List Bool → Bool) (T : ℕ),
        SourceContract p ctx backend mask.length T →
        ∃ c : M.Cfg,
          Computation.RunsIn M.step (runtime p ctx mask.length T)
            (M.init (inputWord ctx mask)) c ∧
          c.state = .inl (backend mask) ∧
          c.tapes out =
            Turing.Tape.mk₁ ((RecoveryProgramSemantics.outputWire backend mask).map some) :=
  ⟨machine p, output s, word_execution p⟩

end Sudoku.RecoveryProgramPrimitive

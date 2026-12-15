import Sudoku.Digits.DigitBatch

/-! Termination on arbitrary finite record streams for the linked raw-query
program. The proof takes a common bound over the calls in the actual stream,
including its empty and repeated-record cases. -/

namespace Sudoku.Frontier.DigitBatch

open OAI.Algorithms.SubexponentialSAT BitProgram

variable {r s l r₀ s₀ l₀ r₁ s₁ l₁ r₂ s₂ l₂ : ℕ}

/-- Source execution with an exact output stack, including the halt. -/
def WordTotal (p : Program r s l) (input output : List Bool) : Prop :=
  ∃ (t : ℕ) (final : StructuredProgram.State r s),
    Trace p t (initial p input) (final.withPC none) ∧
      final.stacks p.outputStack = output

/-- The caller of a decision program observes the head bit on its output stack. -/
def HeadTotal (p : Program r s l) (input : List Bool) (answer : Bool) : Prop :=
  ∃ (t : ℕ) (final : StructuredProgram.State r s),
    Trace p t (initial p input) (final.withPC none) ∧
      (final.stacks p.outputStack).head? = some answer

theorem WordRun.total {p : Program r s l} {input output : List Bool} {B : ℝ}
    (h : WordRun p input output B) : WordTotal p input output := by
  obtain ⟨t, f, ht, hw, _⟩ := h
  exact ⟨t, f, ht, hw⟩

theorem HeadRun.total {p : Program r s l} {input : List Bool} {answer : Bool} {B : ℝ}
    (h : HeadRun p input answer B) : HeadTotal p input answer := by
  obtain ⟨t, f, ht, hw, _⟩ := h
  exact ⟨t, f, ht, hw⟩

private theorem finite_bound {α : Type*} (xs : List α) (P : α → ℝ → Prop)
    (up : ∀ x a b, a ≤ b → P x a → P x b)
    (each : ∀ x ∈ xs, ∃ b, 0 ≤ b ∧ P x b) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ xs, P x B := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha, hx⟩ := each x List.mem_cons_self
    obtain ⟨b, _, ht⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    refine ⟨max a b, ha.trans (le_max_left ..), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact up _ _ _ (le_max_left ..) hx
    · exact up _ _ _ (le_max_right ..) (ht y hy)

/-- The linked program is total on every finite list for which the concrete
preparation, encoding and SAT calls halt, even outside the asymptotic range. -/
theorem source_total
    (outer : Program r₀ s₀ l₀) (encoder : Program r₁ s₁ l₁) (sat : Program r₂ s₂ l₂)
    (input : List Bool) (ws : List (List Bool)) (wire : List Bool → List Bool)
    (answer : List Bool → Bool) (m : ℕ) (hlen : ∀ w ∈ ws, w.length = m)
    (ho : WordTotal outer input (ProgramEncoding.encodeRecords ws))
    (he : ∀ w ∈ ws, WordTotal encoder w.reverse (wire w))
    (hs : ∀ w ∈ ws, HeadTotal sat (wire w) (answer w)) :
    WordTotal (program outer encoder sat) input [ws.any answer] := by
  obtain ⟨t, f, hout, hw⟩ := ho
  have outerBound : WordRun outer input (ProgramEncoding.encodeRecords ws) (t : ℝ) :=
    ⟨t, f, hout, hw, le_rfl⟩
  obtain ⟨E, hE, enc⟩ := finite_bound ws (fun w B => WordRun encoder w.reverse (wire w) B)
    (fun _ _ _ hab hr => hr.mono hab)
    (by
      intro w hw
      obtain ⟨u, g, hrun, hword⟩ := he w hw
      exact ⟨(u : ℝ), Nat.cast_nonneg _, u, g, hrun, hword, le_rfl⟩)
  obtain ⟨S, hS, solver⟩ := finite_bound ws (fun w B => HeadRun sat (wire w) (answer w) B)
    (fun _ _ _ hab hr => hr.mono hab)
    (by
      intro w hw
      obtain ⟨u, g, hrun, hword⟩ := hs w hw
      exact ⟨(u : ℝ), Nat.cast_nonneg _, u, g, hrun, hword, le_rfl⟩)
  exact (source_trace outer encoder sat input ws wire answer m (t : ℝ) E S
    (Nat.cast_nonneg _) hE hS hlen outerBound enc solver).total

end Sudoku.Frontier.DigitBatch

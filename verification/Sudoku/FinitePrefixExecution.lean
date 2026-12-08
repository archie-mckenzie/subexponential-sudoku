import Sudoku.SparseSchedule
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-!
# Completing an eventual runtime bound over finite input families

The machine is unchanged. A finite maximum of genuine trace lengths pays
for the exceptional input sizes. This maximum is a proof-level runtime
bound; the executing machine never computes it or consults an oracle.
-/

namespace Sudoku.FinitePrefixExecution

open OAI.Algorithms.SubexponentialSAT
open Filter Asymptotics BitProgram
open scoped Topology

universe u

variable {α : ℕ → Type u} [∀ b, Fintype (α b)]

/-- The maximum of witness times over all inputs of all sizes below `N`. -/
noncomputable def prefixMaximum (N : ℕ) (witness : ∀ b, α b → ℕ) : ℕ :=
  (Finset.univ : Finset (Σ b : Fin N, α b.val)).sup
    (fun x => witness x.1.val x.2)

theorem le_prefixMaximum (N : ℕ) (witness : ∀ b, α b → ℕ)
    (b : ℕ) (hb : b < N) (x : α b) :
    witness b x ≤ prefixMaximum N witness := by
  exact Finset.le_sup
    (s := (Finset.univ : Finset (Σ b : Fin N, α b.val)))
    (f := fun y => witness y.1.val y.2)
    (Finset.mem_univ (⟨⟨b, hb⟩, x⟩ : Σ b : Fin N, α b.val))

/-- A finite change to a positive runtime function leaves its logarithmic
subexponential bound unchanged. -/
theorem patched_log_subexponential (N cap : ℕ) (tail : ℕ → ℕ)
    (hsmall : (fun b => Real.log (tail b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4)) :
    (fun b => Real.log ((if b < N then cap + 1 else tail b : ℕ) : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4) := by
  apply hsmall.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop N] with b hb
  simp only [if_neg (Nat.not_lt.mpr hb)]

/-- One fixed primitive machine, total on every finite input family, gets
an all-size runtime bound from its actual total traces and an eventual
uniform measured runtime. No finite fallback program is introduced. -/
theorem primitive_completion (M : Computation.PrimitiveMachine)
    (input : ∀ b, α b → List Bool) (answer : ∀ b, α b → Bool)
    (total : ∀ b x, ∃ t : ℕ, ∃ c : M.Cfg,
      Computation.Trace M.step t (M.init (input b x)) c ∧ c.state = .inl (answer b x))
    (tail : ℕ → ℕ) (hpositive : ∀ b, 0 < tail b)
    (heventual : ∀ᶠ b in atTop, ∀ x, M.OutputsInTime (input b x) (answer b x) (tail b))
    (hsmall : (fun b => Real.log (tail b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4)) :
    ∃ time : ℕ → ℕ,
      (∀ b, 0 < time b) ∧
      (∀ b x, M.OutputsInTime (input b x) (answer b x) (time b)) ∧
      time =ᶠ[atTop] tail ∧
      (fun b => Real.log (time b : ℝ)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  classical
  choose steps final htrace hanswer using total
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventual
  let cap := prefixMaximum N steps
  let time := fun b => if b < N then cap + 1 else tail b
  refine ⟨time, ?_, ?_, ?_, patched_log_subexponential N cap tail hsmall⟩
  · intro b
    by_cases hb : b < N <;> simp only [time, hb, ↓reduceIte]
    · omega
    · exact hpositive b
  · intro b x
    by_cases hb : b < N
    · refine ⟨final b x, ⟨steps b x, ?_, htrace b x⟩, hanswer b x⟩
      have h := le_prefixMaximum N steps b hb x
      dsimp [time]
      rw [if_pos hb]
      exact h.trans (Nat.le_succ _)
    · simpa only [time, if_neg hb] using hN b (Nat.not_lt.mp hb) x
  · filter_upwards [eventually_ge_atTop N] with b hb
    simp only [time, if_neg (Nat.not_lt.mpr hb)]

/-- The same completion at the source instruction level. Every small-size
allowance is chosen from an actual halting trace of this exact program. -/
theorem source_completion {r s l : ℕ} (p : Program r s l)
    (input : ∀ b, α b → List Bool) (answer : ∀ b, α b → Bool)
    (total : ∀ b x, ∃ t : ℕ, ∃ final : StructuredProgram.State r s,
      Trace p t (initial p (input b x)) (final.withPC none) ∧
        (final.stacks p.outputStack).head? = some (answer b x))
    (tail : ℕ → ℕ) (hpositive : ∀ b, 0 < tail b)
    (heventual : ∀ᶠ b in atTop, ∀ x,
      ∃ t : ℕ, ∃ final : StructuredProgram.State r s,
        Trace p t (initial p (input b x)) (final.withPC none) ∧ t ≤ tail b ∧
          (final.stacks p.outputStack).head? = some (answer b x))
    (hsmall : (fun b => Real.log (tail b : ℝ)) =o[atTop]
      (fun b : ℕ => (b : ℝ) ^ 4)) :
    ∃ time : ℕ → ℕ,
      (∀ b, 0 < time b) ∧
      (∀ b x, ∃ t : ℕ, ∃ final : StructuredProgram.State r s,
        Trace p t (initial p (input b x)) (final.withPC none) ∧ t ≤ time b ∧
          (final.stacks p.outputStack).head? = some (answer b x)) ∧
      time =ᶠ[atTop] tail ∧
      (fun b => Real.log (time b : ℝ)) =o[atTop] (fun b : ℕ => (b : ℝ) ^ 4) := by
  classical
  choose steps final htrace hanswer using total
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventual
  let cap := prefixMaximum N steps
  let time := fun b => if b < N then cap + 1 else tail b
  refine ⟨time, ?_, ?_, ?_, patched_log_subexponential N cap tail hsmall⟩
  · intro b
    by_cases hb : b < N <;> simp only [time, hb, ↓reduceIte]
    · omega
    · exact hpositive b
  · intro b x
    by_cases hb : b < N
    · refine ⟨steps b x, final b x, htrace b x, ?_, hanswer b x⟩
      have h := le_prefixMaximum N steps b hb x
      dsimp [time]
      rw [if_pos hb]
      exact h.trans (Nat.le_succ _)
    · simpa only [time, if_neg hb] using hN b (Nat.not_lt.mp hb) x
  · filter_upwards [eventually_ge_atTop N] with b hb
    simp only [time, if_neg (Nat.not_lt.mpr hb)]

end Sudoku.FinitePrefixExecution

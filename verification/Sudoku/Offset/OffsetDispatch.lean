import Sudoku.Offset.OffsetSwitch
import Sudoku.Offset.OffsetFinalRate

/-! The single-record control flow. Only the selected program runs.
The short branch is correct on arbitrary lengths of the form b^6, even
where we will actually use the offset branch. Only the latter requires
that the input came from the sparse generator. -/

namespace Sudoku.Frontier.Offset
open NativeSudokuDecision NativeAlgebra
open SimplexRate (target)
open Filter Asymptotics OffsetBackend
open PackedExceptionSchedule (ell)

structure Programs where
  guard : Code
  search : Code
  offset : Code

namespace Programs

def code (p : Programs) : Code := .test p.guard p.offset p.search

/-- The generator needs this condition only when its schedule is valid.
This includes every side at or above the switch. -/
def Admitted (b : ℕ) (w : Bits) : Prop :=
  4*ell (4*b^4) ≤ 4*b^4 → (FinMaskSelection.decode (b^6) w).card < OffsetFinal.capacity b

/-- Independent semantic contracts for each of the three pieces of code. -/
structure Correct (p : Programs) : Prop where
  guard_ok : Switch.Computes p.guard id (fun b _ => useOffset b)
  search_ok : Switch.Computes p.search Switch.searchCost answer
  offset_ok : ∃ T : ℕ → ℕ, Budget target T ∧ ∃ d : ℕ, ∀ (b : ℕ), cutoff ≤ b →
    ∀ w : Bits, w.length = b^6 →
    (FinMaskSelection.decode (b^6) w).card < OffsetFinal.capacity b →
    ∃ n, Run p.offset w [answer b w] n ∧ n ≤ (T b+2)^d

theorem assemble {good : ℕ → Prop} {T : ℕ → ℕ}
    (large : ∀ b, cutoff ≤ b → good b) (budget : Budget target T)
    (fast : Fast (fun r : Record good => T r.val.1) (fun r => r.val.2)
      (fun r => [answer r.val.1 r.val.2])) : ∃ p : Programs, p.Correct := by
  obtain ⟨guard,hg⟩ := Switch.guard_code
  obtain ⟨search,hs⟩ := Switch.search_code
  obtain ⟨_,offset,n,⟨d,hd⟩,ho⟩ := fast
  refine ⟨⟨guard,search,offset⟩,hg,hs,T,budget,d,?_⟩
  intro b hb w hw hc
  let i : Record good := ⟨(b,w),large b hb,hw,hc⟩
  exact ⟨n i,ho i,hd i⟩

/-- Step allowance in the source semantics. The final twelve units pay
for branching on a one-bit result, including the control overhead. -/
def cost (T : ℕ → ℕ) (g s f b : ℕ) : ℕ :=
  (b+2)^g + (if useOffset b then (T b+2)^f else (Switch.searchCost b+2)^s) + 12

theorem cost_budget {T : ℕ → ℕ} (ht : Budget target T) (g s f : ℕ) :
    Budget target (cost T g s f) := by
  have unit : (fun _ : ℕ => (1:ℝ)) =O[atTop] target := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [OffsetFinal.lower] with b h
    simpa only [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg
      ((by norm_num : (0:ℝ) ≤ 1).trans h.1)] using h.1
  have side : Budget target id := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [OffsetFinal.lower] with b h
    have hx := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg b : (0:ℝ) ≤ b))
    simpa only [id_eq, Real.norm_of_nonneg hx] using h.2
  have cg := (side.add (.const unit 2)).pow_all unit g
  have cf := (ht.add (.const unit 2)).pow_all unit f
  apply ((cg.add cf).add (.const unit 12)).mono
  filter_upwards [eventually_ge_atTop cutoff] with b hb
  rw [cost, ite_eq_left ((useOffset_iff b).mpr hb)]
  exact le_rfl

/-- A run bound on every generated record. The exhaustive term occurs
only below the explicit cutoff and never enters the asymptotic estimate. -/
theorem Correct.run {p : Programs} (h : p.Correct) :
    ∃ U : ℕ → ℕ, Budget target U ∧ ∀ (b : ℕ) (w : Bits), w.length = b^6 →
      Admitted b w → ∃ n, Run p.code w [answer b w] n ∧ n ≤ U b := by
  obtain ⟨g,hg⟩ := h.guard_ok
  obtain ⟨s,hs⟩ := h.search_ok
  obtain ⟨T,ht,f,hf⟩ := h.offset_ok
  refine ⟨cost T g s f, cost_budget ht g s f, ?_⟩
  intro b w hw ha
  obtain ⟨m,gm,hm⟩ := hg b w hw
  change Run p.guard w [useOffset b] m at gm
  cases eq : useOffset b with
  | false =>
    obtain ⟨n,rn,hn⟩ := hs b w hw
    rw [eq] at gm
    refine ⟨_,Run.test gm (g := p.search) (f := p.offset) rn,?_⟩
    rw [cost,eq]
    exact Nat.add_le_add_right (Nat.add_le_add hm hn) 12
  | true =>
    have hb := (useOffset_iff b).mp eq
    obtain ⟨n,rn,hn⟩ := hf b hb w hw (ha (cutoff_scheduled b hb).1)
    rw [eq] at gm
    refine ⟨_,Run.test gm (g := p.search) (f := p.offset) rn,?_⟩
    rw [cost,eq]
    exact Nat.add_le_add_right (Nat.add_le_add hm hn) 12

end Programs
end Sudoku.Frontier.Offset

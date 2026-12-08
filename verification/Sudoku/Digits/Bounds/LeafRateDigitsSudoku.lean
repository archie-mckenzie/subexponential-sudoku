import Sudoku.Digits.Encoding.EncodingDigits
import Sudoku.Digits.Bounds.LeafRateDigitsNumbering
import Sudoku.Digits.LeafRateDigits
import Sudoku.Digits.Bounds.LeafRateDigitSchedule

/-! The variable count and the SAT exponent on every restricted Sudoku leaf,
uniformly in clues, for any fixed positive number of digits per cell. -/

namespace Sudoku.Frontier.LeafRateDigitsSudoku

open Filter SparseSchedule SparsifierRuntime
open OAI.Algorithms.SubexponentialSAT

variable {b : ℕ}

abbrev radix (k : ℕ) (K : EncodingLeaf.Leaf b) (c : Cell b) :=
  Digits.rad k (fun c => (Digits.lists K c).length) c

abbrev Var (k : ℕ) (K : EncodingLeaf.Leaf b) := EncodingSize.DigitVar k (radix k K)

abbrev variableCount (k : ℕ) (K : EncodingLeaf.Leaf b) := Fintype.card (Var k K)

def formula (k : ℕ) (K : EncodingLeaf.Leaf b) : SAT.CNF (Fin (variableCount k K)) :=
  SparseCoverCNF.rename (LeafRateDigitsNumbering.index k (radix k K)) (Digits.containerFormula k K)

theorem width_formula (k : ℕ) (K : EncodingLeaf.Leaf b) :
    SAT.WidthAtMost (max 3 (2*k)) (formula k K) :=
  SparseCoverCNF.width_rename _ _ (Digits.containerFormula_width k K)

theorem satisfiable_iff (k : ℕ) (hk : 0 < k) (board : Board b) (K : EncodingLeaf.Leaf b)
    (hK : K ⊆ SetCoverReduction.setFamily board) :
    SAT.Satisfiable (formula k K) ↔ SparseCoverApplication.RestrictedSolution board K :=
  (SparseCoverCNF.satisfiable_rename_equiv
    (Equiv.ofBijective _ (LeafRateDigitsNumbering.index_bijective k (radix k K))) _).trans
    (Digits.containerFormula_correct k K hk.ne' board hK)

theorem solution_iff_some_formula (k : ℕ) (hk : 0 < k) (board : Board b) (ell : ℕ)
    (hell : 0 < ell) (he : ell ≤ b^4) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ K ∈ SparsifiedSudoku.containers board ell, SAT.Satisfiable (formula k K) := by
  rw [SparsifiedSudoku.solution_iff_some_formula board ell hell he]
  apply exists_congr
  intro K
  apply and_congr_right
  intro hK
  have hsub := ((SparsifiedSudoku.container_bounds board ell hell he).2 K hK).1
  exact (SparseCoverApplication.formulaFin_satisfiable_iff board K hsub).trans
    (satisfiable_iff k hk board K hsub).symm

/-- A rough bound suffices for polynomial encoding and simulation factors. -/
theorem variables_poly (k : ℕ) (hk : 0 < k) (board : Board b) (K : EncodingLeaf.Leaf b)
    (hsub : K ⊆ SetCoverReduction.setFamily board) :
    variableCount k K + 1 ≤ (5*k+1)*(b+1)^6 := by
  have hcard := (Finset.card_le_card hsub).trans (SetCoverReduction.setFamily_card_le board)
  have hcap : b^2 ≤ (b^2+1)^k := by
    calc
      _ ≤ (b^2+1)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hk
  have hdens : K.card ≤ b^4 * (b^2+1)^k :=
    hcard.trans ((by ring : b^6 = b^4*b^2).le.trans (Nat.mul_le_mul_left _ hcap))
  have hvars := Digits.containerFormula_vars_le k K hk.ne' board hsub (b^2+1) hdens
  change variableCount k K ≤ _ at hvars
  have hupper : 2*(b^2+1)+3 ≤ 5*(b+1)^2 := by
    calc
      _ ≤ 5*(b^2+1) := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by ring_nf; omega)
  have h4 := Nat.pow_le_pow_left (show b ≤ b+1 by omega) 4
  have hv : variableCount k K ≤ 5*k*(b+1)^6 := by
    calc
      _ ≤ _ := hvars
      _ ≤ k*(b+1)^4 * (5*(b+1)^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left k h4) hupper
      _ = _ := by ring
  have h1 : 1 ≤ (b+1)^6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [Nat.add_mul, Nat.one_mul]
  omega

noncomputable def leaves (k : ℕ) (board : Board b) :=
  SparsifiedSudoku.containers board (LeafRateDigitSchedule.ell k (4*b^4))

/-- For small sizes where the schedule cannot yet sparsify, pass the full
candidate family to the same digit encoding. This also handles the empty grid. -/
noncomputable def allLeaves (k : ℕ) (board : Board b) : Finset (EncodingLeaf.Leaf b) :=
  let ell := LeafRateDigitSchedule.ell k (4*b^4)
  if 0 < ell ∧ ell ≤ b^4 then leaves k board else {SetCoverReduction.setFamily board}

theorem solution_iff_allLeaves (k : ℕ) (hk : 0 < k) (board : Board b) :
    (∃ f : Completion b, IsSolution board f) ↔
      ∃ K ∈ allLeaves k board, SAT.Satisfiable (formula k K) := by
  classical
  by_cases h : 0 < LeafRateDigitSchedule.ell k (4*b^4) ∧ LeafRateDigitSchedule.ell k (4*b^4) ≤ b^4
  · simpa only [allLeaves, ite_eq_left h, leaves] using solution_iff_some_formula k hk board _ h.1 h.2
  · simp only [allLeaves, ite_eq_right h, Finset.mem_singleton, exists_eq_left]
    rw [satisfiable_iff k hk board _ (Finset.Subset.refl _)]
    constructor
    · rintro ⟨f, hf⟩
      have he := ((candidateSet_isExactCover_iff board f).mpr hf).1
      exact ⟨f, hf, fun e hm => Finset.mem_image.mpr ⟨e, he hm, rfl⟩⟩
    · rintro ⟨f, hf, _⟩
      exact ⟨f, hf⟩

private theorem universe_top : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
  tendsto_atTop_mono (fun b => by omega) (tendsto_pow_atTop (by decide : 4 ≠ 0))

/-- A bound on total placements suffices even when the per-cell domains are
very uneven. Constants absorb the conversion between cells and requirements. -/
theorem eventually_variables_of_card (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ (board : Board b) (K : EncodingLeaf.Leaf b),
      K ⊆ SetCoverReduction.setFamily board →
      K.card ≤ 2 * LeafRateDigitSchedule.ell k (4*b^4) * LeafRateDigitSchedule.degree k (4*b^4) →
      (variableCount k K : ℝ) ≤ (259*(k:ℝ)) * ((4*b^4 : ℕ) : ℝ) *
        (logSize (4*b^4))^(3/(2*(k:ℝ)+6)) := by
  filter_upwards [universe_top.eventually (LeafRateDigitSchedule.eventually_container_size_le k hk),
    universe_top.eventually (logSize_tendsto_atTop.eventually (eventually_ge_atTop (1:ℝ)))] with
    b hc hL board K hsub hcard
  let n := 4*b^4
  let y := LeafRateDigitSchedule.y k n
  have hm : K.card ≤ 32 * n * y^(3*k) := hcard.trans hc
  have h128 : 128 ≤ (128:ℕ)^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := 128) (by decide) hk
  have hcap : K.card ≤ b^4*(128*y^3)^k := by
    calc
      _ ≤ _ := hm
      _ = b^4*(128*(y^3)^k) := by change 32*(4*b^4)*y^(3*k) = _; rw [pow_mul]; ring
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hv' := Digits.containerFormula_vars_le k K hk.ne' board hsub (128*y^3) hcap
  have hvR : (variableCount k K : ℝ) ≤ (k:ℝ)*(b:ℝ)^4*(2*(128*(y:ℝ)^3)+3) := by
    exact_mod_cast hv'
  have hL' : 1 ≤ logSize n := hL
  have hpos : 0 < logSize n := by linarith
  have hy := (LeafRateDigitSchedule.sandwich k n).1
  have hcube : (y:ℝ)^3 ≤ (logSize n)^(3/(2*(k:ℝ)+6)) := by
    calc
      _ ≤ ((logSize n)^(1/(LeafRateDigitSchedule.power k : ℝ)))^(3:ℕ) :=
        pow_le_pow_left₀ (by positivity) hy _
      _ = _ := by
        rw [← Real.rpow_mul_natCast hpos.le]
        unfold LeafRateDigitSchedule.power
        push_cast
        congr 1
        ring
  have hreal : (1:ℝ) ≤ (logSize n)^(3/(2*(k:ℝ)+6)) := Real.one_le_rpow hL' (by positivity)
  have hterm : 2*(128*(y:ℝ)^3)+3 ≤ 259*(logSize n)^(3/(2*(k:ℝ)+6)) := by linarith
  have hsmall : (k:ℝ)*b^4 ≤ k*n := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    dsimp [n]; push_cast; nlinarith [show (0:ℝ) ≤ (b:ℝ)^4 by positivity]
  calc
    _ ≤ _ := hvR
    _ ≤ ((k:ℝ)*n)*(259*(logSize n)^(3/(2*(k:ℝ)+6))) :=
      mul_le_mul hsmall hterm (by positivity) (by positivity)
    _ = _ := by ring

theorem eventually_leaf_variables (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b, ∀ K ∈ leaves k board,
      (variableCount k K : ℝ) ≤ (259*(k:ℝ)) * ((4*b^4 : ℕ) : ℝ) *
        (logSize (4*b^4))^(3/(2*(k:ℝ)+6)) := by
  filter_upwards [universe_top.eventually (LeafRateDigitSchedule.eventually_valid k hk),
    eventually_variables_of_card k hk] with b hv hs board K hK
  let ell := LeafRateDigitSchedule.ell k (4*b^4)
  have he : 4 * ell ≤ 4*b^4 := hv.2
  have hh := (SparsifiedSudoku.container_bounds board ell hv.1 (by omega)).2 K hK
  exact hs board K hh.1 hh.2.le

theorem eventually_leaf_exponent (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ board : Board b, ∀ K ∈ leaves k board,
      satExponent (variableCount k K) ≤ 4*(259*(k:ℝ))*((4*b^4:ℕ):ℝ)*
        LeafRateDigits.rate k (4*b^4) := by
  have hC : (1:ℝ) ≤ 259*k := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  filter_upwards [eventually_leaf_variables k hk,
    universe_top.eventually (LeafRateDigits.eventually_digit_sat_le k hk _ hC)] with b hv hs B K hK
  exact hs _ (hv B K hK)

end Sudoku.Frontier.LeafRateDigitsSudoku

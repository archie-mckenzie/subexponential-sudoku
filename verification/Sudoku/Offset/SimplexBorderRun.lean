import Sudoku.Offset.SimplexBorderCost

/-! Charging the two children, every activation of a pair of borders,
the local overhead at each interpolation node and that of the call. -/
namespace Sudoku.Frontier.SimplexBorderRun
open Finset SimplexColorPair SimplexBlockSplit SimplexRate SplitInheritance
noncomputable section

def child (C k N b₀ : ℕ) (E L : ℕ → ℕ) (s : ℕ)
    {X Y : Type*} [Fintype X] [Fintype Y] (p : Pair X) (q : Pair Y) (b : Bool) :=
  allowance C k N b₀ E L s (2*(Fintype.card (Fiber p.1.1 b) + Fintype.card (Fiber q.1.1 b)))

theorem base_le (C k N b₀ : ℕ) (E L : ℕ → ℕ) (s n : ℕ) :
    2^b₀ ≤ allowance C k N b₀ E L s n := by
  unfold allowance
  have h : 0 < overhead (branch C k N E L) s := by unfold overhead; positivity
  exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ (by positivity))

variable (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {D : Type*} [Fintype D] [DecidableEq D]
variable (C k N b₀ : ℕ) (E L : ℕ → ℕ) (s : ℕ) (cost : D → ℕ)

def work :=
  ∑ T ∈ univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < order C k N s),
    ∑ p : Pair (A ⊕ ↥T),
    ∑ W ∈ univ.filter (fun W : Finset D => (∑ d ∈ W, cost d) < order C k N s),
    ∑ q : Pair (B ⊕ ↥W),
      (2^b₀ + child C k N b₀ E L s p q false + child C k N b₀ E L s p q true)

private def side (b : Bool) :=
  ∑ T ∈ univ.filter (fun T : Finset D => (∑ d ∈ T, cost d) < order C k N s),
    ∑ p : Pair (A ⊕ ↥T),
    ∑ W ∈ univ.filter (fun W : Finset D => (∑ d ∈ W, cost d) < order C k N s),
    ∑ q : Pair (B ⊕ ↥W), child C k N b₀ E L s p q b

private def options (C k N : ℕ) (E L : ℕ → ℕ) (s : ℕ) :=
  (SimplexRate.count (E s) (order C k N s) *
    SimplexRate.count (L s) (order C k N s / k))^2

private def cell :=
  2^b₀ * overhead (branch C k N E L) s *
    (s+2)^(2*(Fintype.card A + Fintype.card B) + slots C k N s +
       births (slots C k N) s)

variable (hk : 0 < k) (hpos : ∀ d, 0 < cost d)
    (he : (univ.filter fun d => cost d < k).card ≤ E s)
    (hl : (univ.filter fun d => k ≤ cost d).card ≤ L s)

include hk hpos he hl in
private theorem side_le (b : Bool) :
    side A B C k N b₀ E L s cost b ≤ options C k N E L s * cell A B C k N b₀ E L s := by
  let n := 2*(Fintype.card A + Fintype.card B)
  let bb := births (slots C k N) s
  let t := 2^b₀ * overhead (branch C k N E L) s
  have h := Nat.mul_le_mul_left (t * (s+1)^bb)
    (SimplexBorderCost.both A B (order C k N s) k (E s) (L s) hk cost hpos he hl s b)
  calc
    _ ≤ _ := by
      apply le_trans _ (le_trans h _)
      · apply le_of_eq
        unfold side
        simp only [child,allowance,t,bb,mul_sum]
        apply sum_congr rfl
        intro T _
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro W _
        apply sum_congr rfl
        intro q _
        rw [Nat.add_comm (2*_), pow_add, ← Nat.mul_assoc]
      · change t * (s+1)^bb * (options C k N E L s * (s+2)^(n + 4*order C k N s)) ≤
          _ * (t * (s+2)^(n + slots C k N s + bb))
        calc
          _ ≤ t * (s+2)^bb * (options C k N E L s * (s+2)^(n + slots C k N s)) := by
              unfold slots
              gcongr <;> omega
          _ = _ := by rw [pow_add _ (n + slots C k N s) bb]; ring


include hk hpos he hl in
private theorem work_le :
    work A B C k N b₀ E L s cost ≤ 3*(options C k N E L s * cell A B C k N b₀ E L s) := by
  have hf := side_le A B C k N b₀ E L s cost hk hpos he hl false
  have ht := side_le A B C k N b₀ E L s cost hk hpos he hl true
  refine le_trans (b := side A B C k N b₀ E L s cost false +
      side A B C k N b₀ E L s cost false + side A B C k N b₀ E L s cost true) ?_ (by omega)
  unfold work side
  simp only [sum_add_distrib]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => ?_
  exact base_le _ _ _ _ _ _ _ _

private theorem options_pos : 1 ≤ options C k N E L s := by
  have one (n h : ℕ) : 1 ≤ SimplexRate.count n h := by
    have := SimplexRateChoices.count_mono (Nat.zero_le n) (Nat.zero_le h)
    simpa [SimplexRateChoices.count,SimplexRate.count] using this
  exact Nat.one_le_pow _ _ (Nat.mul_pos (one _ _) (one _ _))

include hk hpos he hl in
/-- One invocation plus all interpolation nodes. Each node has an
overhead, and each term at that node gets a further overhead as well
as the costs of its two child invocations. -/
theorem budget (n : ℕ) (hn : n ≤ 2^(2*k)) :
    2^b₀ + n*(2^b₀ + work A B C k N b₀ E L s cost) ≤
      allowance C k N b₀ E L (s+1) (2*(Fintype.card A + Fintype.card B)) := by
  let r := 2*(Fintype.card A + Fintype.card B)
  let p := options C k N E L s
  let u := cell A B C k N b₀ E L s
  have hc : 2^b₀ ≤ u := by
    have h : 0 < overhead (branch C k N E L) s := by unfold overhead; positivity
    unfold u cell
    exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have loc : 2^b₀ ≤ p * u := hc.trans (Nat.le_mul_of_pos_left _ (options_pos C k N E L s))
  have hw : 2^b₀ + work A B C k N b₀ E L s cost ≤ 4*(p*u) := by
    have h : work A B C k N b₀ E L s cost ≤ 3*(p*u) :=
      work_le A B C k N b₀ E L s cost hk hpos he hl
    omega
  have nm : n * 4 ≤ 2^(4*k+10) := by
    calc
      _ ≤ 2^(2*k)*4 := Nat.mul_le_mul_right _ hn
      _ = 2^(2*k+2) := by rw [pow_add]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : r + births (slots C k N) (s+1) = r + slots C k N s + births (slots C k N) s := by
    simp only [births, sum_range_succ]
    omega
  calc
    _ ≤ u + n*(4*(p*u)) := Nat.add_le_add hc (Nat.mul_le_mul_left n hw)
    _ = u + (n*4)*(p*u) := by rw [Nat.mul_assoc n]
    _ ≤ u + 2^(4*k+10)*(p*u) := Nat.add_le_add_left (Nat.mul_le_mul_right _ nm) _
    _ = (branch C k N E L s + 1)*u := by
      change _ = (2^(4*k+10)*p + 1)*u
      ring
    _ = allowance C k N b₀ E L (s+1) r := by
      rw [allowance,hsum]
      unfold u cell r overhead
      rw [prod_range_succ]
      ring

end
end Sudoku.Frontier.SimplexBorderRun

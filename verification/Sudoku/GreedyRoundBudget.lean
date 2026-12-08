import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Natural-number inequalities for the proved greedy phase costs. These formulas
collect instruction bounds supplied by the phase execution theorems; they do
not define an execution semantics or supply an algorithm by assigning a cost.
The intermediate live-bit bounds charge every preceding phase's actual time.
-/

namespace Sudoku.GreedyRoundBudget

def invoke16 (steps live : ℕ) : ℕ :=
  steps + 2 * (16 * (live + steps)) + 3 * 16 + 10

def familyBits (m r : ℕ) : ℕ := (2 * m + 2) * r + 1
def vertexBits (m : ℕ) : ℕ := 1 + (2 * m + 2) * m
def scoreBits (m r : ℕ) : ℕ := 1 + (2 * r + 2) * m

def activeCost (m r B : ℕ) : ℕ :=
  21 * m + 15 + invoke16 (300 * (m + 1)^3 * (r + 1) + 1) (17 * (B + 3 * m))
def indexCost (m r B : ℕ) : ℕ :=
  3400 * (B + activeCost m r B + (m + 1)^2 + 1)
def countCost (m r B : ℕ) : ℕ :=
  300 * (B + activeCost m r B + indexCost m r B + m + 1)
def thresholdCost (m h : ℕ) : ℕ := 7 * h + 4 * m + 13
def preparationBudget (m r B h : ℕ) : ℕ :=
  activeCost m r B + indexCost m r B + countCost m r B + thresholdCost m h

def clearCost (live : ℕ) : ℕ := 32 * live + 58
def finishCost (live : ℕ) : ℕ := 44 * live + 76
def poolCost (m r fbits live : ℕ) : ℕ :=
  7 * fbits + 8 + invoke16 (4 + r * (42 * m + 40)) (11 * (live + fbits + 1))
def tableCost (m r c : ℕ) : ℕ := 23 + c * (r * (35 * m + 61) + 8 * m + 53)
def scoreCost (m r c vbits live : ℕ) : ℕ :=
  7 * vbits + 5 + invoke16 (tableCost m r c) (11 * (live + vbits))
def selectionSource (sbits vbits : ℕ) : ℕ :=
  1500 * (sbits + 1)^2 + 2 * sbits + 5 * vbits + 18
def selectCost (sbits vbits live : ℕ) : ℕ :=
  invoke16 (selectionSource sbits vbits) (11 * live)
def updateCost (m live : ℕ) : ℕ :=
  21 * m + 2 * (22 * (9 * live + 21 * m)) + 3 * 22 + 10

theorem updateCost_eq (m live : ℕ) : updateCost m live = 945 * m + 396 * live + 76 := by
  unfold updateCost
  omega

def poolLive (live : ℕ) : ℕ := live + clearCost live
def poolBudget (m r live : ℕ) : ℕ := poolCost m r (familyBits m r) (poolLive live)
def scoreLive (m r live : ℕ) : ℕ := poolLive live + poolBudget m r live
def scoreBudget (m r live : ℕ) : ℕ :=
  scoreCost m r m (vertexBits m) (scoreLive m r live)
def selectLive (m r live : ℕ) : ℕ := scoreLive m r live + scoreBudget m r live
def selectBudget (m r live : ℕ) : ℕ :=
  selectCost (scoreBits m r) (vertexBits m) (selectLive m r live)
def updateLive (m r live : ℕ) : ℕ := selectLive m r live + selectBudget m r live
def updateBudget (m r live : ℕ) : ℕ := updateCost m (updateLive m r live)
def queryBudget (m r live : ℕ) : ℕ :=
  clearCost live + poolBudget m r live + scoreBudget m r live +
    selectBudget m r live + updateBudget m r live

/-- This allowance dominates either actual branch and includes both the
branch instruction and a final compiled halt. -/
def roundBudget (m r B h : ℕ) : ℕ :=
  preparationBudget m r B h + 1 +
    queryBudget m r (B + preparationBudget m r B h) +
    finishCost (B + preparationBudget m r B h) + 1

theorem invoke16_mono {n N b B : ℕ} (hn : n ≤ N) (hb : b ≤ B) :
    invoke16 n b ≤ invoke16 N B := by
  unfold invoke16
  omega

theorem clearCost_mono {a b : ℕ} (h : a ≤ b) : clearCost a ≤ clearCost b := by
  unfold clearCost
  omega

theorem finishCost_mono {a b : ℕ} (h : a ≤ b) : finishCost a ≤ finishCost b := by
  unfold finishCost
  omega

theorem poolCost_mono {m r f F b B : ℕ} (hf : f ≤ F) (hb : b ≤ B) :
    poolCost m r f b ≤ poolCost m r F B := by
  unfold poolCost invoke16
  gcongr

theorem scoreCost_mono {m r R c C v V b B : ℕ}
    (hr : r ≤ R) (hc : c ≤ C) (hv : v ≤ V) (hb : b ≤ B) :
    scoreCost m r c v b ≤ scoreCost m R C V B := by
  unfold scoreCost tableCost invoke16
  gcongr

theorem tableCost_mono {m r R c C : ℕ} (hr : r ≤ R) (hc : c ≤ C) :
    tableCost m r c ≤ tableCost m R C := by
  unfold tableCost
  gcongr

theorem selectionSource_mono {s S v V : ℕ} (hs : s ≤ S) (hv : v ≤ V) :
    selectionSource s v ≤ selectionSource S V := by
  unfold selectionSource
  gcongr

theorem selectCost_mono {s S v V b B : ℕ} (hs : s ≤ S) (hv : v ≤ V) (hb : b ≤ B) :
    selectCost s v b ≤ selectCost S V B := by
  unfold selectCost selectionSource invoke16
  gcongr

theorem updateCost_mono {m b B : ℕ} (hb : b ≤ B) :
    updateCost m b ≤ updateCost m B := by
  unfold updateCost
  omega

theorem activeCost_mono {m r B B' : ℕ} (hB : B ≤ B') :
    activeCost m r B ≤ activeCost m r B' := by
  unfold activeCost invoke16
  omega

theorem indexCost_mono {m r B B' : ℕ} (hB : B ≤ B') :
    indexCost m r B ≤ indexCost m r B' := by
  have ha := activeCost_mono (m := m) (r := r) hB
  unfold indexCost
  omega

theorem countCost_mono {m r B B' : ℕ} (hB : B ≤ B') :
    countCost m r B ≤ countCost m r B' := by
  have ha := activeCost_mono (m := m) (r := r) hB
  have hi := indexCost_mono (m := m) (r := r) hB
  unfold countCost
  omega

theorem preparationBudget_mono {m r h B B' : ℕ} (hB : B ≤ B') :
    preparationBudget m r B h ≤ preparationBudget m r B' h := by
  have ha := activeCost_mono (m := m) (r := r) hB
  have hi := indexCost_mono (m := m) (r := r) hB
  have hc := countCost_mono (m := m) (r := r) hB
  unfold preparationBudget
  omega

theorem queryBudget_mono {m r a b : ℕ} (hab : a ≤ b) :
    queryBudget m r a ≤ queryBudget m r b := by
  have hc := clearCost_mono hab
  have hpl : poolLive a ≤ poolLive b := by unfold poolLive; omega
  have hp : poolBudget m r a ≤ poolBudget m r b :=
    poolCost_mono le_rfl hpl
  have hsl : scoreLive m r a ≤ scoreLive m r b := by unfold scoreLive; omega
  have hs : scoreBudget m r a ≤ scoreBudget m r b :=
    scoreCost_mono le_rfl le_rfl le_rfl hsl
  have hql : selectLive m r a ≤ selectLive m r b := by unfold selectLive; omega
  have hq : selectBudget m r a ≤ selectBudget m r b :=
    selectCost_mono le_rfl le_rfl hql
  have hul : updateLive m r a ≤ updateLive m r b := by unfold updateLive; omega
  have hu : updateBudget m r a ≤ updateBudget m r b := updateCost_mono hul
  unfold queryBudget
  omega

theorem roundBudget_mono {m r h B B' : ℕ} (hB : B ≤ B') :
    roundBudget m r B h ≤ roundBudget m r B' h := by
  have hp := preparationBudget_mono (m := m) (r := r) (h := h) hB
  have hl : B + preparationBudget m r B h ≤ B' + preparationBudget m r B' h := by omega
  have hq := queryBudget_mono (m := m) (r := r) hl
  have hf := finishCost_mono hl
  unfold roundBudget
  omega

def scale (m r B h : ℕ) : ℕ := B + m + r + h + 1
def fourth (m r B h : ℕ) : ℕ := (scale m r B h)^4

structure BaseBounds (m r B h : ℕ) : Prop where
  one : 1 ≤ fourth m r B h
  width : m ≤ fourth m r B h
  rows : r ≤ fourth m r B h
  live : B ≤ fourth m r B h
  threshold : h ≤ fourth m r B h
  widthSquare : (m + 1)^2 ≤ fourth m r B h
  activeTerm : (m + 1)^3 * (r + 1) ≤ fourth m r B h
  family : familyBits m r ≤ 5 * fourth m r B h
  vertices : vertexBits m ≤ 5 * fourth m r B h
  scores : scoreBits m r ≤ 5 * fourth m r B h
  scoreSquare : (scoreBits m r + 1)^2 ≤ 4 * fourth m r B h
  poolSource : 4 + r * (42 * m + 40) ≤ 100 * fourth m r B h
  table : tableCost m r m ≤ 200 * fourth m r B h
  selector : selectionSource (scoreBits m r) (vertexBits m) ≤ 10000 * fourth m r B h

theorem base_bounds (m r B h : ℕ) : BaseBounds m r B h := by
  let X := scale m r B h
  let H := fourth m r B h
  have hX : 0 < X := by simp [X, scale] <;> omega
  have hmX : m ≤ X := by simp [X, scale] <;> omega
  have hrX : r ≤ X := by simp [X, scale] <;> omega
  have hBX : B ≤ X := by simp [X, scale] <;> omega
  have hhX : h ≤ X := by simp [X, scale] <;> omega
  have hm1X : m + 1 ≤ X := by simp [X, scale] <;> omega
  have hr1X : r + 1 ≤ X := by simp [X, scale] <;> omega
  have hXH : X ≤ H := Nat.le_self_pow (by decide : 4 ≠ 0) X
  have h1 : 1 ≤ H := by omega
  have hm : m ≤ H := hmX.trans hXH
  have hr : r ≤ H := hrX.trans hXH
  have hB : B ≤ H := hBX.trans hXH
  have hh : h ≤ H := hhX.trans hXH
  have h24 : X^2 ≤ H := Nat.pow_le_pow_right hX (by decide : 2 ≤ 4)
  have h34 : X^3 ≤ H := Nat.pow_le_pow_right hX (by decide : 3 ≤ 4)
  have hm2 : m^2 ≤ H := (Nat.pow_le_pow_left hmX 2).trans h24
  have hws : (m + 1)^2 ≤ H := (Nat.pow_le_pow_left hm1X 2).trans h24
  have hmr : m * r ≤ H := calc
    m * r ≤ X * X := Nat.mul_le_mul hmX hrX
    _ ≤ H := by simpa only [pow_two] using h24
  have hm2r : m^2 * r ≤ H := calc
    m^2 * r ≤ X^2 * X := Nat.mul_le_mul (Nat.pow_le_pow_left hmX 2) hrX
    _ ≤ H := by simpa only [pow_succ] using h34
  have hA : (m + 1)^3 * (r + 1) ≤ H := calc
    (m + 1)^3 * (r + 1) ≤ X^3 * X :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm1X 3) hr1X
    _ = H := by change X^3 * X = X^4; ring
  have hQ : (m + 1)^2 * (r + 1)^2 ≤ H := calc
    (m + 1)^2 * (r + 1)^2 ≤ X^2 * X^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm1X 2) (Nat.pow_le_pow_left hr1X 2)
    _ = H := by change X^2 * X^2 = X^4; ring
  have hF : familyBits m r ≤ 5 * H := by
    unfold familyBits
    nlinarith only [hmr, hr, h1]
  have hV : vertexBits m ≤ 5 * H := by
    unfold vertexBits
    nlinarith only [hm2, hm, h1]
  have hS : scoreBits m r ≤ 5 * H := by
    unfold scoreBits
    nlinarith only [hmr, hm, h1]
  have hS' : scoreBits m r + 1 ≤ 2 * (m + 1) * (r + 1) := by
    unfold scoreBits
    nlinarith
  have hSS : (scoreBits m r + 1)^2 ≤ 4 * H := calc
    (scoreBits m r + 1)^2 ≤ (2 * (m + 1) * (r + 1))^2 :=
      Nat.pow_le_pow_left hS' 2
    _ = 4 * ((m + 1)^2 * (r + 1)^2) := by ring
    _ ≤ 4 * H := Nat.mul_le_mul_left 4 hQ
  have hP : 4 + r * (42 * m + 40) ≤ 100 * H := by
    nlinarith only [hmr, hr, h1]
  have hT : tableCost m r m ≤ 200 * H := by
    unfold tableCost
    nlinarith only [hm2r, hmr, hm2, hm, h1]
  have hSel : selectionSource (scoreBits m r) (vertexBits m) ≤ 10000 * H := by
    unfold selectionSource
    omega
  exact ⟨h1, hm, hr, hB, hh, hws, hA, hF, hV, hS, hSS, hP, hT, hSel⟩

structure PhaseBounds (m r B h : ℕ) : Prop where
  active : activeCost m r B ≤ 10^5 * fourth m r B h
  indices : indexCost m r B ≤ 10^9 * fourth m r B h
  count : countCost m r B ≤ 10^12 * fourth m r B h
  preparation : preparationBudget m r B h ≤ 2 * 10^12 * fourth m r B h
  query : queryBudget m r (B + preparationBudget m r B h) ≤ 2 * 10^26 * fourth m r B h
  finish : finishCost (B + preparationBudget m r B h) ≤ 10^15 * fourth m r B h
  total : roundBudget m r B h ≤ 10^30 * fourth m r B h

/-- Repeated source-program cleanup increases the constants, but all live
bit estimates remain linear in the preceding phase costs. In particular no
new power of the input dimensions is introduced by composition. -/
theorem phase_bounds (m r B h : ℕ) : PhaseBounds m r B h := by
  obtain ⟨h1, hm, hr, hB, hh, hws, hA, hF, hV, hS, hSS, hP, hT, hSel⟩ :=
    base_bounds m r B h
  let H := fourth m r B h
  have ha : activeCost m r B ≤ 10^5 * H := by
    unfold activeCost invoke16
    simp only [Nat.mul_assoc]
    omega
  have hi : indexCost m r B ≤ 10^9 * H := by
    unfold indexCost
    omega
  have hc : countCost m r B ≤ 10^12 * H := by
    unfold countCost
    omega
  have ht : thresholdCost m h ≤ 100 * H := by
    unfold thresholdCost
    omega
  have hp : preparationBudget m r B h ≤ 2 * 10^12 * H := by
    unfold preparationBudget
    omega
  let L := B + preparationBudget m r B h
  have hL : L ≤ 3 * 10^12 * H := by dsimp only [L]; omega
  have hclear : clearCost L ≤ 10^14 * H := by unfold clearCost; omega
  have hpoolLive : poolLive L ≤ 2 * 10^14 * H := by unfold poolLive; omega
  have hpool : poolBudget m r L ≤ 10^17 * H := by
    unfold poolBudget poolCost invoke16
    omega
  have hscoreLive : scoreLive m r L ≤ 2 * 10^17 * H := by unfold scoreLive; omega
  have hscore : scoreBudget m r L ≤ 10^20 * H := by
    unfold scoreBudget scoreCost invoke16
    omega
  have hselectLive : selectLive m r L ≤ 2 * 10^20 * H := by unfold selectLive; omega
  have hselect : selectBudget m r L ≤ 10^23 * H := by
    unfold selectBudget selectCost invoke16
    omega
  have hupdateLive : updateLive m r L ≤ 2 * 10^23 * H := by unfold updateLive; omega
  have hupdate : updateBudget m r L ≤ 10^26 * H := by
    unfold updateBudget updateCost
    omega
  have hquery : queryBudget m r L ≤ 2 * 10^26 * H := by unfold queryBudget; omega
  have hfinish : finishCost L ≤ 10^15 * H := by unfold finishCost; omega
  have htotal : roundBudget m r B h ≤ 10^30 * H := by
    unfold roundBudget
    change preparationBudget m r B h + 1 + queryBudget m r L + finishCost L + 1 ≤ _
    omega
  exact ⟨ha, hi, hc, hp, hquery, hfinish, htotal⟩

theorem roundBudget_le (m r B ell d : ℕ) :
    roundBudget m r B (ell * d) ≤ 10^30 * (B + m + r + ell * d + 1)^4 :=
  (phase_bounds m r B (ell * d)).total

theorem query_branch_le_round (m r B h : ℕ) :
    preparationBudget m r B h + 1 + queryBudget m r (B + preparationBudget m r B h) ≤
      roundBudget m r B h := by unfold roundBudget; omega

theorem stop_branch_le_round (m r B h : ℕ) :
    preparationBudget m r B h + 1 + finishCost (B + preparationBudget m r B h) ≤
      roundBudget m r B h := by unfold roundBudget; omega

end Sudoku.GreedyRoundBudget

import Sudoku.Offset.RefinedContainer
import Sudoku.Offset.DensityScale
import Sudoku.SmallFamilyEnumeration

/-! A logarithmic denominator makes the explicit fingerprint enumeration cost
lower order than the rank-four benchmark. Each resulting container still has
only a polylogarithmic number of placements per cell on average. -/
namespace Sudoku.Frontier.PackedExceptionSchedule

open Filter Asymptotics SparseSchedule
open LeafRateDigitSchedule (halfLog halfLog_pos)
open private log_bounds from Sudoku.Digits.Bounds.LeafRateDigitSchedule
open private valid_of_scale ratio_le_scale fingerprint_log_le_of_bounds from Sudoku.Offset.RefinedContainer
open scoped Topology

def ell (n : ℕ) := n / halfLog n + 1

def degree (n : ℕ) := ContainerEntropy.degree n (ell n)

/-- A common base for the enumeration costs. Every fixed factor of the form
`2^(Aℓ) d^(Bℓ)` is bounded by a fixed power of this quantity. -/
def enumeration (n : ℕ) := 2^(ell n) * degree n^(2*ell n)

theorem admissible : ∀ᶠ n : ℕ in atTop, 0 < ell n ∧ 4 * ell n ≤ n := by
  filter_upwards [logSize_tendsto_atTop.eventually_ge_atTop 32,
    eventually_ge_atTop (8 : ℕ)] with n hL hn
  have hs : 8 ≤ halfLog n := by
    exact_mod_cast (show (8:ℝ) ≤ halfLog n by linarith [(log_bounds n).2])
  exact ⟨Nat.succ_pos _, valid_of_scale hn hs⟩

theorem capacity : ∀ᶠ n : ℕ in atTop,
    ((2 * ell n * degree n : ℕ) : ℝ) ≤ 32 * n * logSize n ^ 3 := by
  filter_upwards [admissible] with n h
  have hr := (ratio_le_scale n _ (halfLog_pos n)).trans (log_bounds n).1
  exact (ContainerEntropy.container_size_le n (ell n) h.1 (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) (by positivity))

private theorem fingerprint_upper : ∀ᶠ n : ℕ in atTop,
    Real.log ((degree n ^ ell n : ℕ) : ℝ) ≤ 64 * n * Real.log (logSize n) / logSize n := by
  filter_upwards [(polylog_div_size_tendsto_zero 1).eventually_lt_const zero_lt_one,
    logSize_tendsto_atTop.eventually_ge_atTop 2, eventually_gt_atTop (0:ℕ)] with n hr hL hn
  rw [pow_one, div_lt_one (Nat.cast_pos.mpr hn)] at hr
  simpa only [degree, ell, show (16:ℝ)*4=64 by norm_num] using
    fingerprint_log_le_of_bounds n (halfLog n) (halfLog_pos n)
      (show 0 < logSize n by linarith) (log_bounds n).2 (log_bounds n).1 hL hr.le

theorem fingerprint_small :
    (fun n => Real.log ((degree n ^ ell n : ℕ) : ℝ)) =o[atTop] CSPRate.exponent := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [fingerprint_upper,
    (Real.tendsto_sqrt_atTop.comp logSize_tendsto_atTop).eventually_ge_atTop (64/ε),
    logSize_tendsto_atTop.eventually_ge_atTop 2] with n hu hs hL
  change 64/ε ≤ Real.sqrt (logSize n) at hs
  have hLp : 0 < logSize n := by linarith
  have hroot : 0 < Real.sqrt (logSize n) := Real.sqrt_pos.mpr hLp
  have hD := Real.log_nonneg (show 1 ≤ logSize n by linarith)
  have he : 0 ≤ CSPRate.exponent n :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hroot.le)
  have hd : 1 ≤ ((degree n ^ ell n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt (pow_pos (ContainerEntropy.degree_pos n (ell n)) _))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd), Real.norm_eq_abs, abs_of_nonneg he]
  apply hu.trans
  have hm := (div_le_iff₀ hε).mp hs
  have h64 : 64 / (logSize n) ≤ ε / Real.sqrt (logSize n) := by
    rw [div_le_div_iff₀ hLp hroot]
    calc
      _ ≤ (Real.sqrt (logSize n)*ε) * Real.sqrt (logSize n) :=
        mul_le_mul_of_nonneg_right hm hroot.le
      _ = ε * (Real.sqrt (logSize n))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hLp.le]
  calc
    _ = ((n:ℝ)*Real.log (logSize n))*(64/logSize n) := by ring
    _ ≤ ((n:ℝ)*Real.log (logSize n))*(ε/Real.sqrt (logSize n)) :=
      mul_le_mul_of_nonneg_left h64 (mul_nonneg (Nat.cast_nonneg _) hD)
    _ = ε*CSPRate.exponent n := by unfold CSPRate.exponent; ring

theorem enumeration_small :
    (fun n => Real.log ((enumeration n : ℕ) : ℝ)) =o[atTop] CSPRate.exponent := by
  apply IsBigO.trans_isLittleO _ fingerprint_small
  apply IsBigO.of_bound 3
  filter_upwards [admissible] with n h
  have hratio : 1 ≤ n / ell n := (Nat.one_le_div_iff h.1).mpr (by omega)
  have hd : 2 ≤ degree n := by
    unfold degree ContainerEntropy.degree
    have := Nat.pow_le_pow_left (show 2 ≤ n / ell n + 1 by omega) 4
    omega
  have hp := Nat.pow_le_pow_left hd (ell n)
  have hu : enumeration n ≤ (degree n ^ ell n)^3 := by
    unfold enumeration
    calc
      _ ≤ degree n^ell n * degree n^(2*ell n) := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; omega
  have he : 1 ≤ ((enumeration n : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < enumeration n by unfold enumeration; exact Nat.mul_pos (by positivity) (pow_pos (by omega) _))
  have hd' : 1 ≤ ((degree n ^ ell n : ℕ) : ℝ) := by exact_mod_cast (show 0 < degree n^ell n from pow_pos (by omega) _)
  have hu' := Real.log_le_log (by linarith : (0:ℝ)<enumeration n) (Nat.cast_le (α:=ℝ).mpr hu)
  push_cast at hu'
  rw [Real.log_pow] at hu'
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg he),
    Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd')]
  simpa only [Nat.cast_ofNat,Nat.cast_pow] using hu'

/-- A pool bound in the block side, applicable to weighted and unweighted
containers whenever their size is at most the standard capacity. -/
theorem board_capacity : ∀ᶠ b : ℕ in atTop,
    ((2*ell (4*b^4)*degree (4*b^4) : ℕ) : ℝ) ≤
      16000 * (b:ℝ)^4 * logSize b ^ 3 := by
  have ht : Tendsto (fun b : ℕ => 4*b^4) atTop atTop :=
    tendsto_atTop_mono (fun b => show b^4 ≤ 4*b^4 by omega) (tendsto_pow_atTop (by decide))
  filter_upwards [ht.eventually capacity] with b hcap
  have hL : logSize (4*b^4) ≤ 5*logSize b := by
    have e : 4*(b:ℝ)^4+16 ≤ ((b:ℝ)+16)^5 := by
      have h0 := Nat.cast_nonneg (α:=ℝ) b
      nlinarith only [h0, pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]
    simpa only [logSize, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.log_pow] using
      Real.log_le_log (by positivity : 0 < 4*(b:ℝ)^4+16) e
  have hLp : 0 ≤ logSize (4*b^4) := Real.log_nonneg (by
    change 1 ≤ ((4*b^4 : ℕ):ℝ)+16
    linarith [Nat.cast_nonneg (α:=ℝ) (4*b^4)])
  have hpow := pow_le_pow_left₀ hLp hL 3
  change ((2*ell (4*b^4)*degree (4*b^4) : ℕ) : ℝ) ≤ 32*((4*b^4 : ℕ):ℝ)*logSize (4*b^4)^3 at hcap
  apply hcap.trans
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ 128*(b:ℝ)^4 by positivity)]

private theorem dp_factor (m t : ℕ) (ht : 1 ≤ t) :
    (m+1)*(2*t+m*(t*(2*t+1))+m+2)+1 ≤ 8*(m+1)^2*t^2 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
  rw [hu]
  ring_nf
  omega

private theorem enumeration_pos (n : ℕ) : 0 < enumeration n :=
  Nat.mul_pos (by positivity) (pow_pos (ContainerEntropy.degree_pos n _) _)

/-- Charged target-DP and witness recovery operations of the weighted
fingerprint enumerator used in the join. The bound is uniform in the
placement weights and in the allowed placement mask. -/
theorem weighted_work_bound {b : ℕ} (P : Finset (Candidate b)) (w : Candidate b → ℕ)
    (h : 4*ell (4*b^4) ≤ 4*b^4) :
    (SmallFamilyEnumeration.enumerate P candidateEdge w Finset.univ 4 (ell (4*b^4))).2 ≤
      8*(b^6+1)^2*enumeration (4*b^4)^8 := by
  let n := 4*b^4
  let e := ell n
  let d := degree n
  let m := P.card
  let t := 2^(4*e)
  have he : 0 < e := Nat.succ_pos _
  have hd : 0 < d := ContainerEntropy.degree_pos n _
  have hi := SmallFamilyEnumeration.enumerate_work_le P candidateEdge w
    (Finset.univ : Finset (Requirement b)) 4 e
  simp only [Finset.card_univ,card_requirement] at hi
  have hcnt := (ContainerEntropy.four_uniform_budget n e he h).le
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have hfac := dp_factor m t ht
  have hmain := hi.trans (Nat.mul_le_mul hcnt hfac)
  have hp : m ≤ b^6 := (Finset.card_le_univ P).trans_eq (card_candidate b)
  have hp' := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) 2)
  have hdextra : d^e ≤ d^(2*e*8) :=
    Nat.pow_le_pow_right hd (by omega)
  have hpower : t^2*(d^e) ≤ enumeration n^8 := by
    change (2^(4*e))^2*(d^e) ≤ (2^e*d^(2*e))^8
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show 4*e*2 = e*8 by omega]
    exact Nat.mul_le_mul_left _ hdextra
  calc
    _ ≤ d^e*(8*(m+1)^2*t^2) := hmain
    _ = 8*(m+1)^2*(t^2*(d^e)) := by ring
    _ ≤ _ := Nat.mul_le_mul hp' hpower

/-- With a polynomial-size raw placement pool, the actual charged enumeration
has log-work little-o of the translated KKN exponent on every board sequence. -/
theorem weighted_work_small (P : (b : ℕ) → Finset (Candidate b))
    (w : (b : ℕ) → Candidate b → ℕ) :
    (fun b => Real.log (((SmallFamilyEnumeration.enumerate (P b) candidateEdge
      (w b) Finset.univ 4 (ell (4*b^4))).2 : ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)) := by
  let n (b : ℕ) := 4*b^4
  let p (b : ℕ) := 8*(b^6+1)^2
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun b => show b^4 ≤ 4*b^4 by omega) (tendsto_pow_atTop (by decide))
  have pp : ∀ᶠ b : ℕ in atTop, p b ≤ 8*(b+1)^12 := by
    filter_upwards with b
    have h : b^6+1 ≤ (b+1)^6 := by ring_nf; omega
    dsimp [p]
    rw [show (12:ℕ) = 6*2 by decide, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  have pc := DensityScale.polynomial 8 12 pp
  have ec := (enumeration_small.comp_tendsto hn).const_mul_left (8:ℝ)
  apply IsBigO.trans_isLittleO _ (pc.add ec)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hn.eventually admissible] with b h
  let v := (SmallFamilyEnumeration.enumerate (P b) candidateEdge (w b) Finset.univ 4 (ell (n b))).2
  have hwork : v ≤ p b * enumeration (n b)^8 := weighted_work_bound (P b) (w b) h.2
  have he : 1 ≤ (enumeration (n b):ℝ) := by exact_mod_cast (enumeration_pos _)
  have hsum : (v:ℝ)+1 ≤ ((p b:ℝ)+1)*(enumeration (n b):ℝ)^8 := by
    have hb : (v:ℝ) ≤ (p b:ℝ)*(enumeration (n b):ℝ)^8 := by exact_mod_cast hwork
    rw [add_mul,one_mul]
    exact add_le_add hb (one_le_pow₀ he)
  have hlog := Real.log_le_log (by positivity : 0 < (v:ℝ)+1) hsum
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  change ‖Real.log ((v:ℝ)+1)‖ ≤ Real.log ((p b:ℝ)+1)+8*Real.log ((enumeration (n b):ℕ):ℝ)
  have a : 0 ≤ Real.log ((v:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) v])
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  simpa only [Nat.cast_ofNat] using hlog

end Sudoku.Frontier.PackedExceptionSchedule

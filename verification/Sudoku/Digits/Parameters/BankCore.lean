import Sudoku.Digits.Parameters.Embed

/-! The schedule circuit computes the exact integer parameters of the fixed-digit reduction.
The scale call is linked through the machine's ordinary work tapes. The eleven remaining
stages are the original binary arithmetic instructions. -/
namespace Sudoku.Frontier.DigitParamBankCore

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls ArithmeticExpressionSupport
open BinaryArithmetic (toNat)
open ParameterScheduleProgram (Data low low_val low_injective updated arithmeticPorts quotientPorts)
open LeafRateDigitSchedule (scale ell degree scale_pos ell_pos)
open DigitParamEmbed (ScaleSource)

variable {k : ℕ}

def values (k n : ℕ) : Fin 13 → ℕ := ![n, 16, n+16, scale k n,
  n / scale k n, 1, ell k n, n / ell k n, n / ell k n + 1,
  (n / ell k n + 1)^2, degree k n, 4, 4 * ell k n]

def stage (s : ScaleSource k) (i : Fin 12) : Cmd 8 22 :=
  if i = 2 then DigitParamEmbed.command s else ParameterScheduleProgram.stage i

def controlPrefix (s : ScaleSource k) : ℕ → Cmd 8 22
  | 0 => .base .skip
  | j+1 => .seq (controlPrefix s j) (if h : j < 12 then stage s ⟨j,h⟩ else .base .skip)

def program (s : ScaleSource k) := compiled (controlPrefix s 12) (low 0) (low 10)

def StageInvariant (k n j B : ℕ) (d : Data) : Prop :=
  (∀ i : Fin 13, i.val ≤ j → toNat (d.stacks (low i)) = values k n i) ∧
  (∀ i : Fin 22, j < i.val → d.stacks i = []) ∧
  ∀ i : Fin 22, (d.stacks i).length ≤ B

theorem frontier_replace {n j B B' : ℕ} {d : Data} (h : StageInvariant k n j B d) (hg : B ≤ B')
    (c : Fin 13) (hc : c.val = j + 1) (rf : Fin 8 → Bool) (word : List Bool)
    (hv : toNat word = values k n c) (hlen : word.length ≤ B') :
    StageInvariant k n (j + 1) (B') (updated d c rf word) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases he : i = c
    · subst i; simpa [updated] using hv
    · have hn : low i ≠ low c := fun h => he (low_injective h)
      simp only [updated, Function.update_of_ne hn]
      have hne : i.val ≠ c.val := fun hval => he (Fin.ext hval)
      exact h.1 i (by omega)
  · intro i hi
    have hn : i ≠ low c := by intro he; have := congrArg Fin.val he; simp at this; omega
    simpa only [updated, Function.update_of_ne hn] using h.2.1 i (by omega)
  · intro i
    by_cases he : i = low c
    · subst i; simpa [updated] using hlen
    · simp only [updated, Function.update_of_ne he]
      exact (h.2.2 i).trans (by omega)


theorem frontier_update {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (c : Fin 13) (hc : c.val = j+1) (rf : Fin 8 → Bool) (word : List Bool)
    (hv : toNat word = values k n c) (hlen : word.length ≤ 2*B+16) :
    StageInvariant k n (j+1) (2*B+16) (updated d c rf word) :=
  frontier_replace h (by omega) c hc rf word hv hlen

theorem widen {n j B B' : ℕ} {d : Data} (h : StageInvariant k n j B d) (hh : B ≤ B') :
    StageInvariant k n j B' d := ⟨h.1,h.2.1,fun i => (h.2.2 i).trans hh⟩

theorem arithmetic_ready {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    ArithmeticCalls.Valid (arithmeticPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem quotient_ready {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    SqrtLog.LeafParameterArithmetic.QuotientReady (quotientPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem constant_step {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (c : Fin 13) (hc : c.val = j + 1) (v : ℕ) (hv : values k n c = v)
    (hsize : v.bits.length ≤ 16) :
    ∃ t e, Eval (pushWord (low c) v.bits) t d e ∧
      StageInvariant k n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  obtain ⟨rf, he⟩ := pushWord_eval (low c) v.bits d
  have hempty : d.stacks (low c) = [] := h.2.1 _ (by simp only [low_val, hc]; omega)
  rw [hempty, List.append_nil] at he
  refine ⟨2 * v.bits.length, updated d c rf v.bits, he,
    frontier_update h c hc rf v.bits ?_ (by omega), ?_⟩
  · exact (bits_value v).trans hv.symm
  · have hp := Nat.pow_le_pow_left (show 16 ≤ B + 16 by omega) 2
    norm_num at hp
    omega

theorem arithmetic_step {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1) (isMul : Bool)
    (hv : values k n c = if isMul then values k n a * values k n b else values k n a + values k n b) :
    ∃ t e, Eval (if isMul then ArithmeticCalls.multiplyAt (arithmeticPorts a b c hca hcb)
        else ArithmeticCalls.addAt (arithmeticPorts a b c hca hcb)) t d e ∧
      StageInvariant k n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  have hr := arithmetic_ready h a b c hca hcb (by omega)
  have hn : ∃ t rf word,
      Eval (if isMul then ArithmeticCalls.multiplyAt (arithmeticPorts a b c hca hcb)
        else ArithmeticCalls.addAt (arithmeticPorts a b c hca hcb)) t d
        (updated d c rf word) ∧
      toNat word = (if isMul then toNat (d.stacks (low a)) * toNat (d.stacks (low b))
        else toNat (d.stacks (low a)) + toNat (d.stacks (low b))) ∧
      word.length ≤ (d.stacks (low a)).length + (d.stacks (low b)).length + 1 ∧
      t ≤ 100 * ((d.stacks (low a)).length + (d.stacks (low b)).length + 1)^2 := by
    cases isMul
    · exact ArithmeticCalls.addAt_eval _ d hr
    · exact ArithmeticCalls.multiplyAt_eval _ d hr
  obtain ⟨t, rf, word, he, hvalue, hlength, htime⟩ := hn
  have hla := h.2.2 (low a)
  have hlb := h.2.2 (low b)
  have hlen : (d.stacks (low a)).length + (d.stacks (low b)).length + 1 ≤
      2 * (B + 16) := by omega
  have hsq := Nat.pow_le_pow_left hlen 2
  refine ⟨t, updated d c rf word, he, frontier_update h c hc rf word ?_ (by omega), ?_⟩
  · rw [h.1 a ha, h.1 b hb] at hvalue
    exact hvalue.trans hv.symm
  · nlinarith

theorem quotient_step {n j B : ℕ} {d : Data} (h : StageInvariant k n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1)
    (hpos : 0 < values k n b) (hv : values k n c = values k n a / values k n b) :
    ∃ t e, Eval (SqrtLog.LeafParameterArithmetic.quotientAt
        (quotientPorts a b c hca hcb)) t d e ∧
      StageInvariant k n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  obtain ⟨t, rf, word, he, hvalue, hlength, htime⟩ :=
    SqrtLog.LeafParameterArithmetic.quotientAt_eval (quotientPorts a b c hca hcb) d
      (quotient_ready h a b c hca hcb (by omega))
      (by change 0 < toNat (d.stacks (low b)); rw [h.1 b hb]; exact hpos)
  change toNat word = toNat (d.stacks (low a)) / toNat (d.stacks (low b)) at hvalue
  change word.length = (d.stacks (low a)).length at hlength
  change t ≤ 150 * ((d.stacks (low a)).length + (d.stacks (low b)).length + 1)^2 at htime
  have hla := h.2.2 (low a)
  have hlb := h.2.2 (low b)
  have hlen : (d.stacks (low a)).length + (d.stacks (low b)).length + 1 ≤
      2 * (B + 16) := by omega
  have hsq := Nat.pow_le_pow_left hlen 2
  refine ⟨t, updated d c rf word, he, frontier_update h c hc rf word ?_ (by omega), ?_⟩
  · rw [h.1 a ha, h.1 b hb] at hvalue
    exact hvalue.trans hv.symm
  · nlinarith

theorem regular_eval (i : Fin 12) (hi : i ≠ 2) {n B : ℕ} {d : Data} (h : StageInvariant k n i.val B d) :
    ∃ t e, Eval (ParameterScheduleProgram.stage i) t d e ∧
      StageInvariant k n (i.val + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  fin_cases i
  · exact constant_step h 1 rfl 16 rfl (by decide)
  · exact arithmetic_step h 0 1 2 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact (hi rfl).elim
  · exact quotient_step h 0 3 4 (by decide) (by decide)
      (by decide) (by decide) rfl (scale_pos k n) rfl
  · exact constant_step h 5 rfl 1 rfl (by decide)
  · exact arithmetic_step h 4 5 6 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact quotient_step h 0 6 7 (by decide) (by decide)
      (by decide) (by decide) rfl (ell_pos k n) rfl
  · exact arithmetic_step h 7 5 8 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · apply arithmetic_step h 8 8 9 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / ell k n + 1)^2 =
      (n / ell k n + 1) * (n / ell k n + 1)
    exact pow_two _
  · apply arithmetic_step h 9 9 10 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / ell k n + 1)^4 =
      (n / ell k n + 1)^2 * (n / ell k n + 1)^2
    ring
  · exact constant_step h 11 rfl 4 rfl (by decide)
  · apply arithmetic_step h 6 11 12 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change 4 * ell k n = ell k n * 4
    exact Nat.mul_comm _ _


def factor (k : ℕ) := 4*k+8
def width (k L j : ℕ) := factor k ^ j * (L+16)
def budget (s : ScaleSource k) (L : ℕ) := (s.C+1032) * (width k L 12 + 16)^(s.D+2)
def timeBound (s : ScaleSource k) (L : ℕ) := 12 * budget s L + 1

private theorem width_pos (k L j : ℕ) : 0 < width k L j :=
  Nat.mul_pos (pow_pos (by dsimp [factor]; omega) _) (by omega)

private theorem width_ge (k L j : ℕ) : 16 ≤ width k L j :=
  (show 16 ≤ L+16 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by dsimp [factor]; omega) _))

private theorem width_succ (k L j : ℕ) : width k L (j+1) = factor k * width k L j := by
  simp only [width,pow_succ]; ring

theorem step_eval (s : ScaleSource k) (i : Fin 12) {n L : ℕ} {d : Data}
    (h : StageInvariant k n i.val (width k L i.val) d) :
    ∃ t e, Eval (stage s i) t d e ∧
      StageInvariant k n (i.val+1) (width k L (i.val+1)) e ∧ t ≤ budget s L := by
  let B := width k L i.val
  have hg : 16 ≤ B := width_ge ..
  have hm : B ≤ width k L 12 := Nat.mul_le_mul_right (L+16)
    (Nat.pow_le_pow_right (show 0 < factor k by dsimp [factor]; omega) i.isLt.le)
  have hwidth : 2*B+16 ≤ factor k * B := by
    have hf : 3 ≤ factor k := by unfold factor; omega
    have := Nat.mul_le_mul_right B hf
    omega
  by_cases hi : i = 2
  · subst i
    obtain ⟨t, rf, word, hev, hv, hl, ht⟩ := DigitParamEmbed.command_eval s d
      (fun i hi => h.2.1 i (by change 2 < i.val; omega))
    have hin : toNat (d.stacks 2) = n+16 := h.1 2 (by decide)
    have htlen : (d.stacks 2).length ≤ B := h.2.2 2
    have hnum : toNat word = scale k n := by
      rw [hin] at hv
      simpa only [LeafRateDigitSchedule.scale, LeafRateDigitSchedule.y, LeafRateDigitSchedule.power,
        LeafRateDigitSchedule.halfLog,Nat.log2_eq_log_two] using hv
    have hls : word.length ≤ factor k * B := by
      have hb : (d.stacks 2).length+1 ≤ 2*B := by omega
      calc
        _ ≤ (2*k+2)*(2*B) := hl.trans (Nat.mul_le_mul_left _ hb)
        _ = (4*k+4)*B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold factor; omega)
    refine ⟨t,_,by simpa [stage] using hev,?_,?_⟩
    · rw [width_succ]
      exact frontier_replace h (by change B ≤ factor k * B; omega) 3 rfl _ _ hnum hls
    · unfold budget
      exact ht.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
        (show (d.stacks 2).length+16 ≤ width k L 12+16 by omega) _))
  · obtain ⟨t,e,hev,hf,ht⟩ := regular_eval i hi h
    refine ⟨t,e,by simpa only [stage, ite_eq_right hi] using hev,?_,?_⟩
    · rw [width_succ]
      exact widen hf hwidth
    · apply ht.trans
      unfold budget
      apply Nat.mul_le_mul (by omega)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right hm 16) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))

theorem initial_frontier (input : List Bool) : StageInvariant k (toNat input) 0 (width k input.length 0)
    (StructuredProgram.ioState (low 0) input) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he : i = 0 := Fin.ext (by omega)
    subst i
    simp [low,values]
  · intro i hi
    have he : i ≠ low 0 := by intro he; have := congrArg Fin.val he; simp [low] at this; omega
    simp [he]
  · intro i
    by_cases he : i = low 0 <;> simp [he,width]

theorem prefix_eval (s : ScaleSource k) (input : List Bool) (j : ℕ) (hj : j ≤ 12) :
    ∃ t d, Eval (controlPrefix s j) t (StructuredProgram.ioState (low 0) input) d ∧
      StageInvariant k (toNat input) j (width k input.length j) d ∧ t ≤ j * budget s input.length := by
  induction j with
  | zero =>
    exact ⟨0,_,.base (.skip _),initial_frontier input,by simp⟩
  | succ j ih =>
    obtain ⟨t,d,ht,hf,hl⟩ := ih (by omega)
    obtain ⟨u,e,hu,hf',hl'⟩ := step_eval s ⟨j,by omega⟩ hf
    refine ⟨t+u,e,?_,hf',?_⟩
    · simpa only [controlPrefix,dite_eq_left (show j < 12 by omega)] using ht.seq hu
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hl hl'

theorem source_correct (s : ScaleSource k) (input : List Bool) :
    ∃ d : Data, RunsIn (program s) (timeBound s input.length) (initial (program s) input)
      (d.withPC none) ∧ toNat (d.stacks 0) = toNat input ∧
      toNat (d.stacks 6) = ell k (toNat input) ∧
      toNat (d.stacks 10) = degree k (toNat input) ∧
      toNat (d.stacks 12) = 4 * ell k (toNat input) ∧
      ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = [] := by
  obtain ⟨t,d,hr,h,ht⟩ := prefix_eval s input 12 le_rfl
  exact ⟨d,⟨t+1, Nat.add_le_add_right ht 1,compiled_halt_trace hr (low 0) (low 10)⟩,
    h.1 0 (by decide), h.1 6 (by decide), h.1 10 (by decide), h.1 12 (by decide),
    fun i hi => h.2.1 i (by omega)⟩

theorem timeBound_poly (s : ScaleSource k) :
    ∃ C D : ℕ, ∀ n L : ℕ, timeBound s L ≤ C*(n+L+16)^D := by
  let F := factor k ^ 12 + 1
  let D := s.D+2
  let A := 12*(s.C+1032)*F^D
  refine ⟨A+1,D,?_⟩
  intro n L
  let X := n+L+16
  have hw : width k L 12 + 16 ≤ F*X := by
    have h := Nat.mul_le_mul_left (factor k ^ 12) (show L+16 ≤ X by dsimp [X]; omega)
    dsimp only [F,width]
    rw [Nat.add_mul,one_mul]
    dsimp only [X] at *
    omega
  have hpow := Nat.pow_le_pow_left hw D
  rw [mul_pow] at hpow
  have hb := Nat.mul_le_mul_left (12*(s.C+1032)) hpow
  change 12*((s.C+1032)*(width k L 12+16)^D)+1 ≤ (A+1)*X^D
  rw [Nat.add_mul A 1 (X^D),one_mul]
  dsimp only [A]
  have hx : 1 ≤ X^D := Nat.succ_le_of_lt (pow_pos (by dsimp [X]; omega) _)
  simp only [Nat.mul_assoc] at hb ⊢
  omega

end Sudoku.Frontier.DigitParamBankCore

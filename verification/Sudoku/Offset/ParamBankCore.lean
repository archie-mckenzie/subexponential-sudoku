import Sudoku.Offset.ParamBankEmbed
import Sudoku.ContainerEntropy

/-! The schedule circuit accepts any positive scale computed by a clean binary subroutine.
The third stage passes the offset input `n+16` to the scale subroutine. The
remaining stages recover the block length, the degree and the quota with binary
arithmetic. A fixed growth factor bounds the lengths of the intermediate words. -/
namespace Sudoku.Frontier.ParamBankCore

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls ArithmeticExpressionSupport
open BinaryArithmetic (toNat)
open ParameterScheduleProgram (Data low low_val low_injective updated arithmeticPorts quotientPorts)
open ParamBankEmbed (ScaleSource)

variable {value scale : ℕ → ℕ} {outputFactor growth : ℕ}

def ell (scale : ℕ → ℕ) (n : ℕ) := n / scale n + 1
def degree (scale : ℕ → ℕ) (n : ℕ) := ContainerEntropy.degree n (ell scale n)

def values (scale : ℕ → ℕ) (n : ℕ) : Fin 13 → ℕ := ![n, 16, n+16, scale n,
  n / scale n, 1, ell scale n, n / ell scale n, n / ell scale n + 1,
  (n / ell scale n + 1)^2, degree scale n, 4, 4 * ell scale n]

def stage (s : ScaleSource value outputFactor) (i : Fin 12) : Cmd 8 22 :=
  if i = 2 then ParamBankEmbed.command s else ParameterScheduleProgram.stage i

def controlPrefix (s : ScaleSource value outputFactor) : ℕ → Cmd 8 22
  | 0 => .base .skip
  | j+1 => .seq (controlPrefix s j) (if h : j < 12 then stage s ⟨j,h⟩ else .base .skip)

def program (s : ScaleSource value outputFactor) := compiled (controlPrefix s 12) (low 0) (low 10)

def StageInvariant (scale : ℕ → ℕ) (n j B : ℕ) (d : Data) : Prop :=
  (∀ i : Fin 13, i.val ≤ j → toNat (d.stacks (low i)) = values scale n i) ∧
  (∀ i : Fin 22, j < i.val → d.stacks i = []) ∧
  ∀ i : Fin 22, (d.stacks i).length ≤ B

theorem frontier_replace {n j B B' : ℕ} {d : Data} (h : StageInvariant scale n j B d) (hg : B ≤ B')
    (c : Fin 13) (hc : c.val = j + 1) (rf : Fin 8 → Bool) (word : List Bool)
    (hv : toNat word = values scale n c) (hlen : word.length ≤ B') :
    StageInvariant scale n (j + 1) (B') (updated d c rf word) := by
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


theorem frontier_update {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (c : Fin 13) (hc : c.val = j+1) (rf : Fin 8 → Bool) (word : List Bool)
    (hv : toNat word = values scale n c) (hlen : word.length ≤ 2*B+16) :
    StageInvariant scale n (j+1) (2*B+16) (updated d c rf word) :=
  frontier_replace h (by omega) c hc rf word hv hlen

theorem widen {n j B B' : ℕ} {d : Data} (h : StageInvariant scale n j B d) (hh : B ≤ B') :
    StageInvariant scale n j B' d := ⟨h.1,h.2.1,fun i => (h.2.2 i).trans hh⟩

theorem arithmetic_ready {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    ArithmeticCalls.Valid (arithmeticPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem quotient_ready {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    SqrtLog.LeafParameterArithmetic.QuotientReady (quotientPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem constant_step {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (c : Fin 13) (hc : c.val = j + 1) (v : ℕ) (hv : values scale n c = v)
    (hsize : v.bits.length ≤ 16) :
    ∃ t e, Eval (pushWord (low c) v.bits) t d e ∧
      StageInvariant scale n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  obtain ⟨rf, he⟩ := pushWord_eval (low c) v.bits d
  have hempty : d.stacks (low c) = [] := h.2.1 _ (by simp only [low_val, hc]; omega)
  rw [hempty, List.append_nil] at he
  refine ⟨2 * v.bits.length, updated d c rf v.bits, he,
    frontier_update h c hc rf v.bits ?_ (by omega), ?_⟩
  · exact (bits_value v).trans hv.symm
  · have hp := Nat.pow_le_pow_left (show 16 ≤ B + 16 by omega) 2
    norm_num at hp
    omega

theorem arithmetic_step {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1) (isMul : Bool)
    (hv : values scale n c = if isMul then values scale n a * values scale n b
      else values scale n a + values scale n b) :
    ∃ t e, Eval (if isMul then ArithmeticCalls.multiplyAt (arithmeticPorts a b c hca hcb)
        else ArithmeticCalls.addAt (arithmeticPorts a b c hca hcb)) t d e ∧
      StageInvariant scale n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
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

theorem quotient_step {n j B : ℕ} {d : Data} (h : StageInvariant scale n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1)
    (hpos : 0 < values scale n b) (hv : values scale n c = values scale n a / values scale n b) :
    ∃ t e, Eval (SqrtLog.LeafParameterArithmetic.quotientAt
        (quotientPorts a b c hca hcb)) t d e ∧
      StageInvariant scale n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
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

theorem regular_eval (hpos : ∀ n, 0 < scale n) (i : Fin 12) (hi : i ≠ 2)
    {n B : ℕ} {d : Data} (h : StageInvariant scale n i.val B d) :
    ∃ t e, Eval (ParameterScheduleProgram.stage i) t d e ∧
      StageInvariant scale n (i.val + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  fin_cases i
  · exact constant_step h 1 rfl 16 rfl (by decide)
  · exact arithmetic_step h 0 1 2 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact (hi rfl).elim
  · exact quotient_step h 0 3 4 (by decide) (by decide)
      (by decide) (by decide) rfl (hpos n) rfl
  · exact constant_step h 5 rfl 1 rfl (by decide)
  · exact arithmetic_step h 4 5 6 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact quotient_step h 0 6 7 (by decide) (by decide)
      (by decide) (by decide) rfl (Nat.succ_pos _) rfl
  · exact arithmetic_step h 7 5 8 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · apply arithmetic_step h 8 8 9 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / ell scale n + 1)^2 =
      (n / ell scale n + 1) * (n / ell scale n + 1)
    exact pow_two _
  · apply arithmetic_step h 9 9 10 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / ell scale n + 1)^4 =
      (n / ell scale n + 1)^2 * (n / ell scale n + 1)^2
    ring
  · exact constant_step h 11 rfl 4 rfl (by decide)
  · apply arithmetic_step h 6 11 12 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change 4 * ell scale n = ell scale n * 4
    exact Nat.mul_comm _ _


def width (growth L j : ℕ) := growth ^ j * (L+16)
def budget (growth : ℕ) (s : ScaleSource value outputFactor) (L : ℕ) := (s.C+1032) * (width growth L 12 + 16)^(s.D+2)
def timeBound (growth : ℕ) (s : ScaleSource value outputFactor) (L : ℕ) := 12 * budget growth s L + 1

private theorem width_ge (growth L j : ℕ) (hg : 0 < growth) : 16 ≤ width growth L j :=
  (show 16 ≤ L+16 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos hg _))

private theorem width_succ (growth L j : ℕ) : width growth L (j+1) = growth * width growth L j := by
  simp only [width,pow_succ]; ring

theorem step_eval (s : ScaleSource value outputFactor) (hsize : 2*outputFactor+3 ≤ growth)
    (hvalue : ∀ n, value (n+16) = scale n) (hpos : ∀ n, 0 < scale n) (i : Fin 12) {n L : ℕ} {d : Data}
    (h : StageInvariant scale n i.val (width growth L i.val) d) :
    ∃ t e, Eval (stage s i) t d e ∧
      StageInvariant scale n (i.val+1) (width growth L (i.val+1)) e ∧ t ≤ budget growth s L := by
  let B := width growth L i.val
  have hg : 16 ≤ B := width_ge _ _ _ (by omega)
  have hm : B ≤ width growth L 12 := Nat.mul_le_mul_right (L+16)
    (Nat.pow_le_pow_right (show 0 < growth by omega) i.isLt.le)
  have hwidth : 2*B+16 ≤ growth * B := by
    have hf : 3 ≤ growth := by omega
    have := Nat.mul_le_mul_right B hf
    omega
  by_cases hi : i = 2
  · subst i
    obtain ⟨t, rf, word, hev, hv, hl, ht⟩ := ParamBankEmbed.command_eval s d
      (fun i hi => h.2.1 i (by change 2 < i.val; omega))
    have hin : toNat (d.stacks 2) = n+16 := h.1 2 (by decide)
    have htlen : (d.stacks 2).length ≤ B := h.2.2 2
    have hnum : toNat word = scale n := hv.trans ((congrArg value hin).trans (hvalue n))
    have hls : word.length ≤ growth * B := by
      have hb : (d.stacks 2).length+1 ≤ 2*B := by omega
      calc
        _ ≤ outputFactor*(2*B) := hl.trans (Nat.mul_le_mul_left _ hb)
        _ = (2*outputFactor)*B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    refine ⟨t,_,by simpa [stage] using hev,?_,?_⟩
    · rw [width_succ]
      exact frontier_replace h (show B ≤ growth * B from Nat.le_mul_of_pos_left _ (by omega)) 3 rfl _ _ hnum hls
    · unfold budget
      exact ht.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
        (show (d.stacks 2).length+16 ≤ width growth L 12+16 by omega) _))
  · obtain ⟨t,e,hev,hf,ht⟩ := regular_eval hpos i hi h
    refine ⟨t,e,by simpa only [stage, ite_eq_right hi] using hev,?_,?_⟩
    · rw [width_succ]
      exact widen hf hwidth
    · apply ht.trans
      unfold budget
      apply Nat.mul_le_mul (by omega)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right hm 16) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))

theorem initial_frontier (input : List Bool) : StageInvariant scale (toNat input) 0 (width growth input.length 0)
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

theorem prefix_eval (s : ScaleSource value outputFactor) (hsize : 2*outputFactor+3 ≤ growth)
    (hvalue : ∀ n, value (n+16) = scale n) (hpos : ∀ n, 0 < scale n) (input : List Bool) (j : ℕ) (hj : j ≤ 12) :
    ∃ t d, Eval (controlPrefix s j) t (StructuredProgram.ioState (low 0) input) d ∧
      StageInvariant scale (toNat input) j (width growth input.length j) d ∧ t ≤ j * budget growth s input.length := by
  induction j with
  | zero =>
    exact ⟨0,_,.base (.skip _),initial_frontier input,by simp⟩
  | succ j ih =>
    obtain ⟨t,d,ht,hf,hl⟩ := ih (by omega)
    obtain ⟨u,e,hu,hf',hl'⟩ := step_eval s hsize hvalue hpos ⟨j,by omega⟩ hf
    refine ⟨t+u,e,?_,hf',?_⟩
    · simpa only [controlPrefix,dite_eq_left (show j < 12 by omega)] using ht.seq hu
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hl hl'

theorem source_correct (s : ScaleSource value outputFactor) (hsize : 2*outputFactor+3 ≤ growth)
    (hvalue : ∀ n, value (n+16) = scale n) (hpos : ∀ n, 0 < scale n) (input : List Bool) :
    ∃ d : Data, RunsIn (program s) (timeBound growth s input.length) (initial (program s) input)
      (d.withPC none) ∧ toNat (d.stacks 0) = toNat input ∧
      toNat (d.stacks 6) = ell scale (toNat input) ∧
      toNat (d.stacks 10) = degree scale (toNat input) ∧
      toNat (d.stacks 12) = 4 * ell scale (toNat input) ∧
      ∀ i : Fin 22, 13 ≤ i.val → d.stacks i = [] := by
  obtain ⟨t,d,hr,h,ht⟩ := prefix_eval s hsize hvalue hpos input 12 le_rfl
  exact ⟨d,⟨t+1, Nat.add_le_add_right ht 1,compiled_halt_trace hr (low 0) (low 10)⟩,
    h.1 0 (by decide), h.1 6 (by decide), h.1 10 (by decide), h.1 12 (by decide),
    fun i hi => h.2.1 i (by omega)⟩

/-- For a fixed source, the binary header length controls every bank stage. -/
theorem timeBound_word (growth : ℕ) (s : ScaleSource value outputFactor) :
    ∃ C : ℕ, ∀ L : ℕ, timeBound growth s L ≤ C*(L+16)^(s.D+2) := by
  let F := growth ^ 12 + 1
  let D := s.D+2
  let A := 12*(s.C+1032)*F^D
  refine ⟨A+1,?_⟩
  intro L
  let X := L+16
  have hw : width growth L 12 + 16 ≤ F*X := by
    dsimp only [F,width]
    rw [Nat.add_mul,one_mul]
    dsimp only [X] at *
    omega
  have hpow := Nat.pow_le_pow_left hw D
  rw [mul_pow] at hpow
  have hb := Nat.mul_le_mul_left (12*(s.C+1032)) hpow
  change 12*((s.C+1032)*(width growth L 12+16)^D)+1 ≤ (A+1)*X^D
  rw [Nat.add_mul A 1 (X^D),one_mul]
  dsimp only [A]
  have hx : 1 ≤ X^D := Nat.succ_le_of_lt (pow_pos (by dsimp [X]; omega) _)
  simp only [Nat.mul_assoc] at hb ⊢
  omega

theorem timeBound_poly (growth : ℕ) (s : ScaleSource value outputFactor) :
    ∃ C D : ℕ, ∀ n L : ℕ, timeBound growth s L ≤ C*(n+L+16)^D := by
  obtain ⟨C, hC⟩ := timeBound_word growth s
  refine ⟨C, s.D+2, fun n L => (hC L).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Sudoku.Frontier.ParamBankCore

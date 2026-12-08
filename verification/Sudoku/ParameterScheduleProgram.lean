import Sudoku.ComputableContainerSchedule
import Sudoku.ScheduleLogCall
import OAI.Algorithms.SubexponentialSAT.ArithmeticExpressionSupport
import OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafParameterArithmeticQuotient

/-!
# A fixed program computing the integer sparsification parameters

The program receives a binary universe size. Constants are emitted by fixed
bit instructions, logarithms use the verified finite logarithm table, and
quotients use binary long division. No schedule parameter is supplied as
unpaid advice. The twelve stages use a fixed set of 8 registers and 22 stacks.
-/

namespace Sudoku.ParameterScheduleProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ArithmeticExpressionSupport
open BinaryArithmetic (toNat)
open ComputableContainerSchedule

abbrev Data := State 8 22

def low (i : Fin 13) : Fin 22 := i.castAdd 9

def work : Fin 6 ↪ Fin 22 where
  toFun i := ⟨13 + i.val, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega

@[simp] theorem low_val (i : Fin 13) : (low i).val = i.val := rfl

theorem low_injective : Function.Injective low := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 22 => k.val) h)

theorem work_ne_low (i : Fin 6) (j : Fin 13) : work i ≠ low j := by
  intro h
  have he := congrArg Fin.val h
  have hj := j.isLt
  change 13 + i.val = j.val at he
  omega

def arithmeticPorts (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) :
    ArithmeticCalls.Ports 22 where
  left := low a
  right := low b
  out := low c
  work := ⟨fun i => work i.castSucc, by
    intro i j h
    have := work.injective h
    exact Fin.ext (congrArg (fun k : Fin 6 => k.val) this)⟩
  out_ne_left := fun h => hca (low_injective h)
  out_ne_right := fun h => hcb (low_injective h)
  work_ne_left := fun i => work_ne_low i.castSucc a
  work_ne_right := fun i => work_ne_low i.castSucc b
  work_ne_out := fun i => work_ne_low i.castSucc c

def quotientPorts (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) :
    SqrtLog.LeafParameterArithmetic.QuotientPorts 22 where
  left := low a
  right := low b
  out := low c
  work := work
  out_ne_left := fun h => hca (low_injective h)
  out_ne_right := fun h => hcb (low_injective h)
  work_ne_left := fun i => work_ne_low i a
  work_ne_right := fun i => work_ne_low i b
  work_ne_out := fun i => work_ne_low i c

def logarithmPorts : ScheduleLogCall.Ports 22 where
  source := low 2
  out := low 3
  work := ⟨![20, 21], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
  out_ne_source := by decide
  work_ne_source := by intro i; fin_cases i <;> decide
  work_ne_out := by intro i; fin_cases i <;> decide

/-- Static source stages: all numeric indices are part of the finite code. -/
def stage : Fin 12 → Cmd 8 22 := ![
  pushWord (low 1) (16 : ℕ).bits,
  ArithmeticCalls.addAt (arithmeticPorts 0 1 2 (by decide) (by decide)),
  ScheduleLogCall.command logarithmPorts,
  SqrtLog.LeafParameterArithmetic.quotientAt
    (quotientPorts 0 3 4 (by decide) (by decide)),
  pushWord (low 5) (1 : ℕ).bits,
  ArithmeticCalls.addAt (arithmeticPorts 4 5 6 (by decide) (by decide)),
  SqrtLog.LeafParameterArithmetic.quotientAt
    (quotientPorts 0 6 7 (by decide) (by decide)),
  ArithmeticCalls.addAt (arithmeticPorts 7 5 8 (by decide) (by decide)),
  ArithmeticCalls.multiplyAt (arithmeticPorts 8 8 9 (by decide) (by decide)),
  ArithmeticCalls.multiplyAt (arithmeticPorts 9 9 10 (by decide) (by decide)),
  pushWord (low 11) (4 : ℕ).bits,
  ArithmeticCalls.multiplyAt (arithmeticPorts 6 11 12 (by decide) (by decide))]

def controlPrefix : ℕ → Cmd 8 22
  | 0 => .base .skip
  | j + 1 => .seq (controlPrefix j) (if h : j < 12 then stage ⟨j, h⟩ else .base .skip)

def command : Cmd 8 22 := controlPrefix 12

def program := compiled command (low 0) (low 10)

/-- The values assigned to the thirteen data ports, in execution order. -/
def values (n : ℕ) : Fin 13 → ℕ := ![n, 16, n + 16, scale n,
  n / scale n, 1, fingerprintLimit n, n / fingerprintLimit n,
  n / fingerprintLimit n + 1, (n / fingerprintLimit n + 1)^2,
  degree n, 4, 4 * fingerprintLimit n]

theorem scale_eq_doubleLog (n : ℕ) :
    scale n = Nat.log2 (Nat.log2 (n + 16)) := by
  have hinner : 4 ≤ Nat.log 2 (n + 16) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num)
  have houter : 1 ≤ Nat.log 2 (Nat.log 2 (n + 16)) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  simp only [scale, NatLogLogBounds.scale, Nat.log2_eq_log_two]
  exact max_eq_right houter

/-- Registers may contain arbitrary intermediate bits. Work and as-yet
unassigned data ports are physically empty. -/
def Frontier (n j B : ℕ) (d : Data) : Prop :=
  (∀ i : Fin 13, i.val ≤ j → toNat (d.stacks (low i)) = values n i) ∧
  (∀ i : Fin 22, j < i.val → d.stacks i = []) ∧
  ∀ i : Fin 22, (d.stacks i).length ≤ B

def updated (d : Data) (c : Fin 13) (rf : Fin 8 → Bool) (word : List Bool) : Data :=
  ⟨rf, Function.update d.stacks (low c) word⟩

theorem frontier_update {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (c : Fin 13) (hc : c.val = j + 1) (rf : Fin 8 → Bool) (word : List Bool)
    (hv : toNat word = values n c) (hlen : word.length ≤ 2 * B + 16) :
    Frontier n (j + 1) (2 * B + 16) (updated d c rf word) := by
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

theorem arithmetic_ready {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    ArithmeticCalls.Valid (arithmeticPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem quotient_ready {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b) (hc : j < c.val) :
    SqrtLog.LeafParameterArithmetic.QuotientReady (quotientPorts a b c hca hcb) d := by
  refine ⟨h.2.1 (low c) hc, ?_⟩
  intro i
  exact h.2.1 _ (by change j < 13 + i.val; have := c.isLt; omega)

theorem constant_step {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (c : Fin 13) (hc : c.val = j + 1) (v : ℕ) (hv : values n c = v)
    (hsize : v.bits.length ≤ 16) :
    ∃ t e, Eval (pushWord (low c) v.bits) t d e ∧
      Frontier n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  obtain ⟨rf, he⟩ := pushWord_eval (low c) v.bits d
  have hempty : d.stacks (low c) = [] := h.2.1 _ (by simp only [low_val, hc]; omega)
  rw [hempty, List.append_nil] at he
  refine ⟨2 * v.bits.length, updated d c rf v.bits, he,
    frontier_update h c hc rf v.bits ?_ (by omega), ?_⟩
  · exact (bits_value v).trans hv.symm
  · have hp := Nat.pow_le_pow_left (show 16 ≤ B + 16 by omega) 2
    norm_num at hp
    omega

theorem arithmetic_step {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1) (isMul : Bool)
    (hv : values n c = if isMul then values n a * values n b else values n a + values n b) :
    ∃ t e, Eval (if isMul then ArithmeticCalls.multiplyAt (arithmeticPorts a b c hca hcb)
        else ArithmeticCalls.addAt (arithmeticPorts a b c hca hcb)) t d e ∧
      Frontier n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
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

theorem quotient_step {n j B : ℕ} {d : Data} (h : Frontier n j B d)
    (a b c : Fin 13) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a.val ≤ j) (hb : b.val ≤ j) (hc : c.val = j + 1)
    (hpos : 0 < values n b) (hv : values n c = values n a / values n b) :
    ∃ t e, Eval (SqrtLog.LeafParameterArithmetic.quotientAt
        (quotientPorts a b c hca hcb)) t d e ∧
      Frontier n (j + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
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

theorem logarithm_step {n B : ℕ} {d : Data} (h : Frontier n 2 B d) :
    ∃ t e, Eval (ScheduleLogCall.command logarithmPorts) t d e ∧
      Frontier n 3 (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  have hready : ScheduleLogCall.Ready logarithmPorts d := by
    refine ⟨h.2.1 (low 3) (by decide), ?_⟩
    intro i
    fin_cases i <;> exact h.2.1 _ (by decide)
  obtain ⟨t, rf, word, he, hvalue, hlength, htime⟩ :=
    ScheduleLogCall.command_eval_polynomial logarithmPorts d hready
  change toNat word = Nat.log2 (Nat.log2 (toNat (d.stacks (low 2)))) at hvalue
  change word.length ≤ (d.stacks (low 2)).length at hlength
  change t ≤ 64 * ((d.stacks (low 2)).length + 1)^2 at htime
  have hl := h.2.2 (low 2)
  have hsq := Nat.pow_le_pow_left (show (d.stacks (low 2)).length + 1 ≤ B + 16 by omega) 2
  refine ⟨t, updated d 3 rf word, he, frontier_update h 3 rfl rf word ?_ (by omega), ?_⟩
  · rw [h.1 2 (by decide)] at hvalue
    change toNat word = scale n
    rw [scale_eq_doubleLog]
    exact hvalue
  · nlinarith

theorem stage_eval (i : Fin 12) {n B : ℕ} {d : Data} (h : Frontier n i.val B d) :
    ∃ t e, Eval (stage i) t d e ∧
      Frontier n (i.val + 1) (2 * B + 16) e ∧ t ≤ 1000 * (B + 16)^2 := by
  fin_cases i
  · exact constant_step h 1 rfl 16 rfl (by decide)
  · exact arithmetic_step h 0 1 2 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact logarithm_step h
  · exact quotient_step h 0 3 4 (by decide) (by decide)
      (by decide) (by decide) rfl (scale_pos n) rfl
  · exact constant_step h 5 rfl 1 rfl (by decide)
  · exact arithmetic_step h 4 5 6 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · exact quotient_step h 0 6 7 (by decide) (by decide)
      (by decide) (by decide) rfl (fingerprintLimit_pos n) rfl
  · exact arithmetic_step h 7 5 8 (by decide) (by decide)
      (by decide) (by decide) rfl false rfl
  · apply arithmetic_step h 8 8 9 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / fingerprintLimit n + 1)^2 =
      (n / fingerprintLimit n + 1) * (n / fingerprintLimit n + 1)
    exact pow_two _
  · apply arithmetic_step h 9 9 10 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change (n / fingerprintLimit n + 1)^4 =
      (n / fingerprintLimit n + 1)^2 * (n / fingerprintLimit n + 1)^2
    ring
  · exact constant_step h 11 rfl 4 rfl (by decide)
  · apply arithmetic_step h 6 11 12 (by decide) (by decide)
      (by decide) (by decide) rfl true
    change 4 * fingerprintLimit n = fingerprintLimit n * 4
    exact Nat.mul_comm _ _

def width (L : ℕ) : ℕ → ℕ
  | 0 => L
  | j + 1 => 2 * width L j + 16

theorem width_add_sixteen (L j : ℕ) : width L j + 16 = 2^j * (L + 16) := by
  induction j with
  | zero => simp [width]
  | succ j ih => simp only [width, pow_succ]; nlinarith

def timeBound (L : ℕ) : ℕ := 1000 * 12 * (2^12 * (L + 16))^2 + 1

theorem initial_frontier (input : List Bool) :
    Frontier (toNat input) 0 input.length (StructuredProgram.ioState (low 0) input) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have he : i = 0 := Fin.ext (by omega)
    subst i
    simp [low, values]
  · intro i hi
    have he : i ≠ low 0 := by intro he; have := congrArg Fin.val he; simp [low] at this; omega
    simp [he]
  · intro i
    by_cases he : i = low 0 <;> simp [he]

theorem prefix_eval (input : List Bool) (j : ℕ) (hj : j ≤ 12) :
    ∃ t d, Eval (controlPrefix j) t (StructuredProgram.ioState (low 0) input) d ∧
      Frontier (toNat input) j (width input.length j) d ∧
      t ≤ 1000 * j * (2^j * (input.length + 16))^2 := by
  induction j with
  | zero =>
    exact ⟨0, StructuredProgram.ioState (low 0) input,
      .base (.skip _), initial_frontier input, by simp⟩
  | succ j ih =>
    obtain ⟨t, d, he, hf, ht⟩ := ih (by omega)
    obtain ⟨u, e, hu, hfe, hut⟩ := stage_eval ⟨j, by omega⟩ hf
    refine ⟨t + u, e, ?_, hfe, ?_⟩
    · simpa only [controlPrefix, dite_eq_left (show j < 12 by omega)] using he.seq hu
    · rw [width_add_sixteen] at hut
      have hmono : (2^j * (input.length + 16))^2 ≤
          (2^(j+1) * (input.length + 16))^2 := by
        apply Nat.pow_le_pow_left
        rw [pow_succ]
        have heq : 2^j * 2 * (input.length + 16) =
            2 * (2^j * (input.length + 16)) := by ring
        rw [heq]
        omega
      have hbound := Nat.mul_le_mul_left (1000 * (j + 1)) hmono
      nlinarith

/-- Actual source execution, with all schedule values on fixed data ports.
The auxiliary `4*ell` output permits the caller to implement its finite-size
fallback using a paid binary comparison. -/
theorem source_correct (input : List Bool) :
    ∃ d : Data, RunsIn program (timeBound input.length) (initial program input)
        (d.withPC none) ∧
      toNat (d.stacks (low 0)) = toNat input ∧
      toNat (d.stacks (low 3)) = scale (toNat input) ∧
      toNat (d.stacks (low 6)) = fingerprintLimit (toNat input) ∧
      toNat (d.stacks (low 10)) = degree (toNat input) ∧
      toNat (d.stacks (low 12)) = 4 * fingerprintLimit (toNat input) ∧
      (∀ i : Fin 22, 13 ≤ i.val → d.stacks i = []) ∧
      ∀ i : Fin 22, (d.stacks i).length ≤ 2^12 * (input.length + 16) := by
  obtain ⟨t, d, he, hf, ht⟩ := prefix_eval input 12 le_rfl
  refine ⟨d, ⟨t + 1, Nat.add_le_add_right ht 1,
    compiled_halt_trace he (low 0) (low 10)⟩,
    hf.1 0 (by decide), hf.1 3 (by decide), hf.1 6 (by decide),
    hf.1 10 (by decide), hf.1 12 (by decide), ?_, ?_⟩
  · intro i hi; exact hf.2.1 i (by omega)
  · intro i
    have h := hf.2.2 i
    have hw := width_add_sixteen input.length 12
    omega

/-- One fixed primitive machine computes the parameters for every binary
input. Its simulation factor is independent of that input. -/
theorem primitive_correct (input : List Bool) :
    ∃ d : Data, Computation.RunsIn (primitive program).step
        (primitiveOverhead program * timeBound input.length)
        ((primitive program).init input) (primitiveCfg program (d.withPC none)) ∧
      toNat (d.stacks (low 3)) = scale (toNat input) ∧
      toNat (d.stacks (low 6)) = fingerprintLimit (toNat input) ∧
      toNat (d.stacks (low 10)) = degree (toNat input) ∧
      toNat (d.stacks (low 12)) = 4 * fingerprintLimit (toNat input) := by
  obtain ⟨d, hr, _, hs, hl, hd, h4, _, _⟩ := source_correct input
  refine ⟨d, ?_, hs, hl, hd, h4⟩
  simpa only [primitive_initial] using primitive_execution program hr

end Sudoku.ParameterScheduleProgram

import Sudoku.BitProgramPipeline
import Sudoku.SATBatchPrimitive

/-! A digit-encoder call and a fixed-width SAT call execute in a shared source
program. Repeating this program over a framed mask list includes the parser,
short-circuit disjunction, bank copying, and register and stack reset costs. -/
namespace Sudoku.Frontier.DigitBatch

open OAI.Algorithms.SubexponentialSAT BitProgram
open SATBatchController

abbrev Word := List Bool

/-- The output port contains the full specified word at a bounded halt. -/
def WordRun {r s l : ℕ} (p : Program r s l) (input out : Word) (bound : ℝ) : Prop :=
  ∃ (t : ℕ) (final : StructuredProgram.State r s),
    Trace p t (initial p input) (final.withPC none) ∧ final.stacks p.outputStack = out ∧
      (t : ℝ) ≤ bound

/-- A SAT call need only report its decision on the head of its output tape. -/
def HeadRun {r s l : ℕ} (p : Program r s l) (input : Word) (out : Bool) (bound : ℝ) : Prop :=
  ∃ (t : ℕ) (final : StructuredProgram.State r s),
    Trace p t (initial p input) (final.withPC none) ∧ (final.stacks p.outputStack).head? = some out ∧
      (t : ℝ) ≤ bound

theorem WordRun.mono {r s l : ℕ} {p : Program r s l} {input out : Word} {a b : ℝ}
    (h : WordRun p input out a) (hab : a ≤ b) : WordRun p input out b := by
  obtain ⟨t,d,ht,ho,hb⟩ := h
  exact ⟨t,d,ht,ho,hb.trans hab⟩

theorem HeadRun.mono {r s l : ℕ} {p : Program r s l} {input : Word} {out : Bool} {a b : ℝ}
    (h : HeadRun p input out a) (hab : a ≤ b) : HeadRun p input out b := by
  obtain ⟨t,d,ht,ho,hb⟩ := h
  exact ⟨t,d,ht,ho,hb.trans hab⟩

variable {r₁ s₁ l₁ r₂ s₂ l₂ : ℕ}

def linkBound (r s : ℕ) (input first second : ℝ) : ℝ :=
  10*first + 9*input + 3*(s : ℝ) + r + second + 6

theorem link_word (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    {input mid out : Word} {a b : ℝ} (hp : WordRun p input mid a) (hq : WordRun q mid out b) :
    WordRun (BitProgramPipeline.program p q) input out (linkBound r₁ s₁ input.length a b) := by
  obtain ⟨tp,dp,hp,hop,htp⟩ := hp
  obtain ⟨tq,dq,hq,hoq,htq⟩ := hq
  obtain ⟨t, d, ht, hb, ho⟩ := BitProgramPipeline.source_trace p q input mid tp tq dp dq hp hop hq
  refine ⟨t,d,ht,ho.trans hoq,?_⟩
  have hn := (Nat.cast_le (α := ℝ)).mpr hb
  unfold BitProgramPipeline.sourceBound at hn
  unfold linkBound
  push_cast at hn
  linarith

theorem link_head (p : Program r₁ s₁ l₁) (q : Program r₂ s₂ l₂)
    {input mid : Word} {out : Bool} {a b : ℝ} (hp : WordRun p input mid a) (hq : HeadRun q mid out b) :
    HeadRun (BitProgramPipeline.program p q) input out (linkBound r₁ s₁ input.length a b) := by
  obtain ⟨tp,dp,hp,hop,htp⟩ := hp
  obtain ⟨tq,dq,hq,hoq,htq⟩ := hq
  obtain ⟨t, d, ht, hb, ho⟩ := BitProgramPipeline.source_trace p q input mid tp tq dp dq hp hop hq
  refine ⟨t,d,ht,(congrArg List.head? ho).trans hoq,?_⟩
  have hn := (Nat.cast_le (α := ℝ)).mpr hb
  unfold BitProgramPipeline.sourceBound at hn
  unfold linkBound
  push_cast at hn
  linarith

/-- The charge per visited record, including the cost of clearing all work ports. -/
def recordCost (r s : ℕ) (m h : ℝ) : ℝ := 3*h + 9*m + 3*(s : ℝ) + r + 20

private theorem collect {r s l : ℕ} (p : Program r s l) (xs : List Word)
    (bit : Word → Bool) (m : ℕ) (H : ℝ) (hm : ∀ w ∈ xs, w.length = m)
    (exec : ∀ w ∈ xs, HeadRun p w.reverse (bit w) H) :
    ∃ runs : List (Run p),
      words runs = xs.map List.reverse ∧ resultBit runs = xs.any bit ∧
      (budget runs : ℝ) ≤ xs.length * recordCost r s m H := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons w ws ih =>
    obtain ⟨rest,hw,hb,ht⟩ := ih (fun v hv => hm v (.tail _ hv))
      (fun v hv => exec v (.tail _ hv))
    obtain ⟨n,d,hn,ho,hbound⟩ := exec w (.head _)
    let first : Run p := ⟨w.reverse, bit w,n,d,hn,ho⟩
    refine ⟨first::rest,by simp [first,hw],by simp [first,hb],?_⟩
    have hlen := hm w List.mem_cons_self
    have he : (allowance first : ℝ) ≤ recordCost r s m H := by
      unfold allowance recordCost
      simp only [first, List.length_reverse, hlen]
      push_cast
      linarith
    rw [budget_cons, Nat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem batch_source {r s l : ℕ} (p : Program r s l) (xs : List Word)
    (bit : Word → Bool) (m : ℕ) (H : ℝ) (hm : ∀ w ∈ xs, w.length = m)
    (exec : ∀ w ∈ xs, HeadRun p w.reverse (bit w) H) :
    WordRun (SATBatchController.program p)
      (wireWords (xs.reverse.map List.reverse)) [xs.any bit]
      ((xs.length : ℝ) * recordCost r s m H + 9) := by
  obtain ⟨runs,hw,hb,ht⟩ := collect p xs.reverse bit m H
    (fun w h => hm w (List.mem_reverse.mp h)) (fun w h => exec w (List.mem_reverse.mp h))
  obtain ⟨t,d,hr,hn,ho⟩ := SATBatchController.program_trace p runs
  rw [hw] at hr
  rw [hb, List.any_reverse] at ho
  rw [List.length_reverse] at ht
  have hreal := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hreal
  exact ⟨t,d,hr,ho,by linarith⟩

end Sudoku.Frontier.DigitBatch

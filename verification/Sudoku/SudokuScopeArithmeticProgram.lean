import Sudoku.SudokuUnaryHorner
import Sudoku.SudokuInputArithmetic

/-!
Four fixed calls to the same unary Horner routine pack a Sudoku requirement
index. The base and the four digits are runtime words. The finite instruction
table does not depend on them. Stacks 5--8 retain the digits; stacks 2--4 are
restored empty. The initial prefix is the requirement-class tag.
-/

namespace Sudoku.SudokuScopeArithmeticProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open SubexpIndexWidthProgram (unary)

abbrev Data := State 3 9
abbrev Code := Cmd 3 9

def stackPort (i : Fin 5) : Fin 9 := Fin.castLE (by decide) i

theorem stackPort_injective : Function.Injective stackPort := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin 9 => i.val) h)

def smallState (d : Data) : SudokuUnaryHorner.Data :=
  ⟨d.regs, fun i => d.stacks (stackPort i)⟩

private theorem state_ext {a b : Data} (hr : a.regs = b.regs)
    (hs : a.stacks = b.stacks) : a = b := by
  cases a
  cases b
  cases hr
  cases hs
  rfl

private theorem embed_smallState (d : Data) :
    embedState id stackPort d (smallState d) = d := by
  apply state_ext
  · funext i
    exact embedState_register id stackPort d (smallState d) Function.injective_id i
  · funext i
    by_cases h : ∃ j, stackPort j = i
    · obtain ⟨j, rfl⟩ := h
      exact embedState_stack id stackPort d (smallState d) stackPort_injective j
    · exact embedState_stack_frame id stackPort d (smallState d) i h

/-- A fixed embedding of the five-stack arithmetic routine. -/
def horner : Code :=
  .call (ProgramLinking.liftProgram SudokuUnaryHorner.program id stackPort)

/-- The compiler's return instruction is included in the cost. -/
theorem horner_eval (A B C : ℕ) (d : Data)
    (hA : d.stacks 0 = unary A) (hB : d.stacks 1 = unary B)
    (hC : d.stacks 2 = unary C) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ t e, Eval horner t d e ∧
      e.stacks = Function.update d.stacks 0 (unary (A * B + C)) ∧
      t ≤ SudokuUnaryHorner.cost A B C + 1 := by
  obtain ⟨t, e, he, hs, ht⟩ := SudokuUnaryHorner.command_eval A B C (smallState d)
    hA hB hC h3 h4
  have hcall := eval_call_lifted SudokuUnaryHorner.program id stackPort d
    Function.injective_id stackPort_injective
    (compiled_halt_trace he 0 0)
  rw [embed_smallState] at hcall
  refine ⟨t + 1, embedState id stackPort d e, hcall, ?_, by omega⟩
  funext i
  by_cases h : ∃ j, stackPort j = i
  · obtain ⟨j, rfl⟩ := h
    rw [embedState_stack id stackPort d e stackPort_injective j, hs]
    fin_cases j <;> simp [smallState, stackPort]
  · rw [embedState_stack_frame id stackPort d e i h]
    have hi : i ≠ 0 := by
      intro hi
      apply h
      exact ⟨0, by simpa [stackPort] using hi.symm⟩
    simp [hi]

def digitPort (i : Fin 4) : Fin 9 := ⟨5 + i.val, by omega⟩

def copyDigit (i : Fin 4) : Code :=
  .call (StackRoutines.copyProgram (digitPort i) 2 4 0 1)

def copiedDigit (i : Fin 4) (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks (digitPort i) 2 d.stacks⟩

def clearDigit : Code := .call (StackRoutines.clearProgram 2 0 1)

def clearedDigit (d : Data) : Data :=
  ⟨readRegs d.regs 0 1 none, Function.update d.stacks 2 []⟩

def round (i : Fin 4) : Code := .seq (copyDigit i) (.seq horner clearDigit)

def roundCost (A B C : ℕ) : ℕ := A * (10 * B + 7) + 19 * C + 19

theorem copyDigit_eval (i : Fin 4) (d : Data) (h4 : d.stacks 4 = []) :
    Eval (copyDigit i) (7 * (d.stacks (digitPort i)).length + 5) d (copiedDigit i d) :=
  .call _ (ListRegisterProgram.copy_run (digitPort i) 2 4 0 1
    (by intro h; have := congrArg Fin.val h; simp [digitPort] at this; omega)
    (by intro h; have := congrArg Fin.val h; simp [digitPort] at this; omega)
    (by decide) (by decide) d.regs d.stacks h4)

theorem clearDigit_eval (d : Data) :
    Eval clearDigit (2 * (d.stacks 2).length + 3) d (clearedDigit d) :=
  .call _ (ListRegisterProgram.clear_run 2 0 1 d.regs d.stacks)

/-- A round preserves every input word, changing only the accumulated prefix. -/
theorem round_eval (i : Fin 4) (A B C : ℕ) (d : Data)
    (hA : d.stacks 0 = unary A) (hB : d.stacks 1 = unary B)
    (hC : d.stacks (digitPort i) = unary C)
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) :
    ∃ t e, Eval (round i) t d e ∧
      e.stacks = Function.update d.stacks 0 (unary (A * B + C)) ∧
      t ≤ roundCost A B C := by
  let f := copiedDigit i d
  have hf0 : f.stacks 0 = unary A := by
    simpa [f, copiedDigit, StackRoutines.copyStacks] using hA
  have hf1 : f.stacks 1 = unary B := by
    simpa [f, copiedDigit, StackRoutines.copyStacks] using hB
  have hf2 : f.stacks 2 = unary C := by
    simp [f, copiedDigit, StackRoutines.copyStacks, hC, h2]
  have hf3 : f.stacks 3 = [] := by
    simpa [f, copiedDigit, StackRoutines.copyStacks] using h3
  have hf4 : f.stacks 4 = [] := by
    simpa [f, copiedDigit, StackRoutines.copyStacks] using h4
  have hcopy := copyDigit_eval i d h4
  simp only [hC, unary, List.length_replicate] at hcopy
  obtain ⟨t, e, he, hs, ht⟩ := horner_eval A B C f hf0 hf1 hf2 hf3 hf4
  have he2 : e.stacks 2 = unary C := by simp [hs, hf2]
  have hclear := clearDigit_eval e
  simp only [he2, unary, List.length_replicate] at hclear
  refine ⟨(7 * C + 5) + (t + (2 * C + 3)), clearedDigit e,
    hcopy.seq (he.seq hclear), ?_, ?_⟩
  · funext j
    by_cases hj0 : j = 0
    · subst j
      simp [clearedDigit, hs]
    · by_cases hj2 : j = 2
      · subst j
        simp [clearedDigit, hj0, h2]
      · simp [clearedDigit, hs, hj0, hj2, f, copiedDigit, StackRoutines.copyStacks]
  · unfold roundCost SudokuUnaryHorner.cost at *
    omega

/-- Exactly four fixed rounds; there is no input-sized unrolling. -/
def command : Code := .seq (round 0) (.seq (round 1) (.seq (round 2) (round 3)))

def program := compiled command 0 0

def cost (b tag d₀ d₁ d₂ d₃ : ℕ) : ℕ :=
  roundCost tag b d₀ + roundCost (tag * b + d₀) b d₁ +
    roundCost ((tag * b + d₀) * b + d₁) b d₂ +
    roundCost (((tag * b + d₀) * b + d₁) * b + d₂) b d₃

/-- The four input digits and the base survive the computation; only stack 0
changes, to the packed requirement index. -/
theorem command_eval (b tag d₀ d₁ d₂ d₃ : ℕ) (d : Data)
    (h0 : d.stacks 0 = unary tag) (h1 : d.stacks 1 = unary b)
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = unary d₀) (h6 : d.stacks 6 = unary d₁)
    (h7 : d.stacks 7 = unary d₂) (h8 : d.stacks 8 = unary d₃) :
    ∃ t e, Eval command t d e ∧
      e.stacks = Function.update d.stacks 0 (unary (InputIndices.pack4 b tag d₀ d₁ d₂ d₃)) ∧
      t ≤ cost b tag d₀ d₁ d₂ d₃ := by
  obtain ⟨t₀, e₀, he₀, hs₀, ht₀⟩ := round_eval 0 tag b d₀ d h0 h1 h5 h2 h3 h4
  obtain ⟨t₁, e₁, he₁, hs₁, ht₁⟩ := round_eval 1 (tag * b + d₀) b d₁ e₀
    (by simp [hs₀]) (by simpa [hs₀] using h1) (by simpa [hs₀, digitPort] using h6)
    (by simpa [hs₀] using h2) (by simpa [hs₀] using h3) (by simpa [hs₀] using h4)
  have hs₁' : e₁.stacks = Function.update d.stacks 0 (unary ((tag * b + d₀) * b + d₁)) := by
    simpa [hs₀] using hs₁
  obtain ⟨t₂, e₂, he₂, hs₂, ht₂⟩ := round_eval 2 ((tag * b + d₀) * b + d₁) b d₂ e₁
    (by simp [hs₁']) (by simpa [hs₁'] using h1) (by simpa [hs₁', digitPort] using h7)
    (by simpa [hs₁'] using h2) (by simpa [hs₁'] using h3) (by simpa [hs₁'] using h4)
  have hs₂' : e₂.stacks = Function.update d.stacks 0
      (unary (((tag * b + d₀) * b + d₁) * b + d₂)) := by
    simpa [hs₁'] using hs₂
  obtain ⟨t₃, e₃, he₃, hs₃, ht₃⟩ := round_eval 3 (((tag * b + d₀) * b + d₁) * b + d₂) b d₃ e₂
    (by simp [hs₂']) (by simpa [hs₂'] using h1) (by simpa [hs₂', digitPort] using h8)
    (by simpa [hs₂'] using h2) (by simpa [hs₂'] using h3) (by simpa [hs₂'] using h4)
  refine ⟨t₀ + (t₁ + (t₂ + t₃)), e₃, he₀.seq (he₁.seq (he₂.seq he₃)), ?_, ?_⟩
  · simpa [hs₂', InputIndices.pack4] using hs₃
  · unfold cost
    omega

theorem primitive_run (b tag d₀ d₁ d₂ d₃ : ℕ) (d : Data)
    (h0 : d.stacks 0 = unary tag) (h1 : d.stacks 1 = unary b)
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = unary d₀) (h6 : d.stacks 6 = unary d₁)
    (h7 : d.stacks 7 = unary d₂) (h8 : d.stacks 8 = unary d₃) :
    ∃ e : Data, Computation.RunsIn (BitProgram.primitive program).step
      (BitProgram.primitiveOverhead program * (cost b tag d₀ d₁ d₂ d₃ + 1))
      (BitProgram.primitiveCfg program (d.withPC (some program.entry)))
      (BitProgram.primitiveCfg program (e.withPC none)) ∧
      e.stacks = Function.update d.stacks 0 (unary (InputIndices.pack4 b tag d₀ d₁ d₂ d₃)) := by
  obtain ⟨t, e, he, hs, ht⟩ := command_eval b tag d₀ d₁ d₂ d₃ d
    h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨e, (StructuredCalls.primitive_execution he 0 0).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1)), hs⟩

/-- A uniform arithmetic bound for all four requirement classes and every
valid coordinate digit. The bound also covers the degenerate base zero. -/
theorem cost_le (b tag d₀ d₁ d₂ d₃ : ℕ) (htag : tag ≤ 3)
    (h₀ : d₀ ≤ b) (h₁ : d₁ ≤ b) (h₂ : d₂ ≤ b) (h₃ : d₃ ≤ b) :
    cost b tag d₀ d₁ d₂ d₃ ≤ 128 * (b + 1) ^ 4 := by
  have hm : cost b tag d₀ d₁ d₂ d₃ ≤ cost b 3 b b b b := by
    unfold cost roundCost
    gcongr
  calc
    _ ≤ cost b 3 b b b b := hm
    _ ≤ 128 * (b + 1) ^ 4 := by
      unfold cost roundCost
      nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4)]

/-- The separate fixed width call packs tag 4 followed by four zero digits. -/
theorem width_cost_le (b : ℕ) : cost b 4 0 0 0 0 ≤ 128 * (b + 1) ^ 4 := by
  unfold cost roundCost
  nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4)]

/-- This helper is instantiated only at one of the four fixed class tags. -/
private def constantPushes : ℕ → Code
  | 0 => .base .skip
  | n + 1 => .seq (.base (.atom (.push 0 0))) (constantPushes n)

private def pushedConstants (n : ℕ) (d : Data) : Data :=
  ⟨d.regs, Function.update d.stacks 0 (unary n ++ d.stacks 0)⟩

private theorem constantPushes_eval (n : ℕ) (d : Data) (hr : d.regs 0 = true) :
    Eval (constantPushes n) n d (pushedConstants n d) := by
  induction n generalizing d with
  | zero =>
      have hd : pushedConstants 0 d = d := by
        apply state_ext (a := pushedConstants 0 d) (b := d) rfl
        simp [pushedConstants, unary]
      rw [hd]
      exact .base (.skip d)
  | succ n ih =>
      let e := (StructuredProgram.Atom.push (r := 3) (s := 9) 0 0).eval d
      have he : e.regs 0 = true := hr
      have hp := Eval.base (StructuredProgram.Eval.atom
        (StructuredProgram.Atom.push (r := 3) (s := 9) 0 0) d)
      have hh := hp.seq (ih e he)
      have hs : pushedConstants n e = pushedConstants (n + 1) d := by
        apply state_ext (a := pushedConstants n e) (b := pushedConstants (n + 1) d) rfl
        funext j
        by_cases hj : j = 0
        · subst j
          simp [pushedConstants, e, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
            StructuredProgram.State.ofCfg, execInstr, hr, unary, List.replicate_add,
            List.append_assoc]
        · simp [pushedConstants, e, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
            StructuredProgram.State.ofCfg, execInstr, hj]
      rw [hs] at hh
      simpa [constantPushes, Nat.add_comm] using hh

/-- Four finite initializer instances. The tag is a static choice of one of
four requirement classes, never a runtime-dependent program-size parameter. -/
def seedTag (tag : Fin 4) : Code :=
  .seq (.base (.atom (.set 0 true))) (constantPushes tag.val)

def seeded (tag : Fin 4) (d : Data) : Data :=
  ⟨Function.update d.regs 0 true, Function.update d.stacks 0 (unary tag.val)⟩

theorem seedTag_eval (tag : Fin 4) (d : Data) (h0 : d.stacks 0 = []) :
    Eval (seedTag tag) (tag.val + 1) d (seeded tag d) := by
  let e := (StructuredProgram.Atom.set (r := 3) (s := 9) 0 true).eval d
  have he : e.regs 0 = true := by
    simp [e, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]
  have h := (Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 3) (s := 9) 0 true) d)).seq
      (constantPushes_eval tag.val e he)
  have hs : pushedConstants tag.val e = seeded tag d := by
    apply state_ext (a := pushedConstants tag.val e) (b := seeded tag d) rfl
    simp [pushedConstants, seeded, e, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr, h0]
  rw [hs] at h
  simpa [seedTag, Nat.add_comm] using h

/-- Each of these four fixed programs starts with an empty prefix stack. -/
def taggedCommand (tag : Fin 4) : Code := .seq (seedTag tag) command

theorem taggedCommand_eval (tag : Fin 4) (b d₀ d₁ d₂ d₃ : ℕ) (d : Data)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = unary b)
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = unary d₀) (h6 : d.stacks 6 = unary d₁)
    (h7 : d.stacks 7 = unary d₂) (h8 : d.stacks 8 = unary d₃) :
    ∃ t e, Eval (taggedCommand tag) t d e ∧
      e.stacks = Function.update d.stacks 0
        (unary (InputIndices.pack4 b tag.val d₀ d₁ d₂ d₃)) ∧
      t ≤ tag.val + 1 + cost b tag.val d₀ d₁ d₂ d₃ := by
  have hs := seedTag_eval tag d h0
  obtain ⟨t, e, he, hw, ht⟩ := command_eval b tag.val d₀ d₁ d₂ d₃ (seeded tag d)
    (by simp [seeded]) (by simpa [seeded] using h1)
    (by simpa [seeded] using h2) (by simpa [seeded] using h3)
    (by simpa [seeded] using h4) (by simpa [seeded] using h5)
    (by simpa [seeded] using h6) (by simpa [seeded] using h7)
    (by simpa [seeded] using h8)
  exact ⟨tag.val + 1 + t, e, hs.seq he, by simpa [seeded] using hw, by omega⟩

def taggedProgram (tag : Fin 4) := compiled (taggedCommand tag) 0 0

/-- Polynomial bit-machine work for each of the four fixed projection
programs, including its constant tag initialization and outer halt. -/
theorem tagged_primitive_run (tag : Fin 4) (b d₀ d₁ d₂ d₃ : ℕ) (d : Data)
    (h0 : d.stacks 0 = []) (h1 : d.stacks 1 = unary b)
    (h2 : d.stacks 2 = []) (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = [])
    (h5 : d.stacks 5 = unary d₀) (h6 : d.stacks 6 = unary d₁)
    (h7 : d.stacks 7 = unary d₂) (h8 : d.stacks 8 = unary d₃)
    (hd₀ : d₀ ≤ b) (hd₁ : d₁ ≤ b) (hd₂ : d₂ ≤ b) (hd₃ : d₃ ≤ b) :
    ∃ e : Data, Computation.RunsIn (BitProgram.primitive (taggedProgram tag)).step
      (BitProgram.primitiveOverhead (taggedProgram tag) * (132 * (b + 1) ^ 4 + 1))
      (BitProgram.primitiveCfg (taggedProgram tag)
        (d.withPC (some (taggedProgram tag).entry)))
      (BitProgram.primitiveCfg (taggedProgram tag) (e.withPC none)) ∧
      e.stacks = Function.update d.stacks 0
        (unary (InputIndices.pack4 b tag.val d₀ d₁ d₂ d₃)) := by
  obtain ⟨t, e, he, hs, ht⟩ := taggedCommand_eval tag b d₀ d₁ d₂ d₃ d
    h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hc := cost_le b tag.val d₀ d₁ d₂ d₃ (by omega) hd₀ hd₁ hd₂ hd₃
  have hp : 0 < (b + 1) ^ 4 := by positivity
  have hb : t ≤ 132 * (b + 1) ^ 4 := by have := tag.isLt; omega
  exact ⟨e, (StructuredCalls.primitive_execution he 0 0).mono
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb 1)), hs⟩

end Sudoku.SudokuScopeArithmeticProgram

import Sudoku.Digits.Compiler.Kernel

/-! Execute one finite word-expression kernel on a single physical input tape. -/
namespace Sudoku.Frontier.DigitWireCall

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls DigitWireLang

/-- The input stays on tape zero. The destination starts empty, so the
kernel's prepend operation produces its computed word in forward order. -/
def program {e : Expr 1} (K : Kernel e) :=
  let l := Layout.standard 1 e.slots
  compiled (K.command l) (l.inputs 0) l.dst

theorem kernel_trace {e : Expr 1} (K : Kernel e) (bits : Word) :
    ∃ t, ∃ f : StructuredProgram.State 2 (1+1+e.slots),
      Trace (program K) t (initial (program K) bits) (f.withPC none) ∧
      f.stacks (program K).outputStack = e.eval (fun _ => bits) ∧
      t ≤ e.budget bits.length + 1 := by
  let l := Layout.standard 1 e.slots
  let d : State 2 _ := StructuredProgram.ioState (l.inputs 0) bits
  have input : ∀ i, d.stacks (l.inputs i) = bits := by
    intro i
    exact ite_eq_left (congrArg l.inputs (Subsingleton.elim i (0 : Fin 1)))
  have empty : d.stacks l.dst = [] := by
    simp [d, (l.input_ne_dst 0).symm]
  obtain ⟨t,f,ht,hf,dt⟩ := K.correct l d bits.length
    (fun i => by simp [d, l.work_ne_input i 0])
    (fun i => by rw [input])
  refine ⟨t+1, f, compiled_halt_trace ht (l.inputs 0) l.dst, ?_, by omega⟩
  change f.stacks l.dst = _
  simp only [hf, Function.update_self, input, empty, List.append_nil]

/-- Transfer a unary-input polynomial evaluated at the mask length to a
polynomial in the block side, including the terminal instruction. -/
theorem budget_side (e : Expr 1) :
    ∃ C d : ℕ, ∀ b : ℕ, e.budget (b^6) + 1 ≤ C * (b+1)^d := by
  obtain ⟨C,d,h⟩ := e.budget_poly
  refine ⟨C+1, 6*d, ?_⟩
  intro b
  have base : b^6 + 1 ≤ (b+1)^6 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self b) (by decide : 6 ≠ 0)
  have power := Nat.pow_le_pow_left base d
  rw [← pow_mul] at power
  calc
    e.budget (b^6) + 1 ≤ C * (b^6+1)^d + 1 := Nat.add_le_add_right (h _) 1
    _ ≤ C * (b+1)^(6*d) + (b+1)^(6*d) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left C power) (Nat.one_le_pow _ _ (by omega))
    _ = _ := by ring

end Sudoku.Frontier.DigitWireCall

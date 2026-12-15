import Sudoku.Digits.Wire.Call
import Sudoku.Digits.Wire.Clauses
import Sudoku.Digits.MaskCNF.Keep
import Sudoku.Digits.Wire.Encoder

/-! A single finite instruction table for each fixed positive digit count.
Its only input is a placement mask. It computes the block side, counts the
enabled candidates of each cell, assigns consecutive variable numbers, and
writes the sorted self-delimiting bit string consumed by the SAT program. -/
namespace Sudoku.Frontier.DigitWire

open OAI.Algorithms.SubexponentialSAT DigitWireLang
open DigitWireMembership DigitWireMembershipNumberExpr DigitWireMembershipKeep

def body (k : ℕ) : Expr 2 :=
  DigitWireClauses.serialize (max 3 (2*k)) (dimE k (.arg 0) (.arg 1))
    (keep k (.arg 1) (.arg 2) (.arg 0))

theorem body_eval (k b : ℕ) (hk : 0 < k) (bits : Word) :
    (body k).eval (DigitWireCall.args b bits) = Encoding.encodeCNF (formula k b bits) := by
  unfold body
  refine DigitWireClauses.eval_serialize _ _ _ (DigitWireCall.args b bits)
    (formula k b bits) ?_ (width_formula k b bits) ?_
  · rw [eval_dimE k hk, List.length_replicate]
    change DigitWireMembershipNumber.base k
      (rad k (List.replicate b true).length bits) ((List.replicate b true).length^4) = _
    simp only [List.length_replicate]
    rfl
  · intro q hq _
    let v : Fin 3 → Word := Fin.cons (List.replicate q true) (DigitWireCall.args b bits)
    have hb : ((Expr.arg (1 : Fin 3)).eval v).length = b := by
      change (List.replicate b true).length = b
      exact List.length_replicate
    have hm : (Expr.arg (2 : Fin 3)).eval v = bits := rfl
    have hx : ((Expr.arg (0 : Fin 3)).eval v).length = q := by
      change (List.replicate q true).length = q
      exact List.length_replicate
    have h := head_keep_true k hk (.arg 1) (.arg 2) (.arg 0) v (by
      rwa [hx, hb, hm])
    let clauseFound : ℕ → Word → ℕ → Prop := fun side mask key => ∃ C ∈ formula k side mask,
      (Encoding.clauseNumbers C).toFinset = (DigitWireClausesOrder.decode
        (2*varCount k side mask+1) (max 3 (2*k)) key).toFinset
    change _ ↔ clauseFound ((Expr.arg (1 : Fin 3)).eval v).length
      ((Expr.arg (2 : Fin 3)).eval v) ((Expr.arg (0 : Fin 3)).eval v).length at h
    change _ ↔ clauseFound b bits q
    rwa [hb,hm,hx] at h

/-- The finite instruction table is determined by the digit count alone. -/
def program (k : ℕ) := DigitWireCall.program (DigitWireCall.withSide (body k)).kernel

theorem program_trace (k : ℕ) (hk : 0 < k) :
    ∃ C d : ℕ, ∀ b (bits : Word), bits.length = b^6 →
      ∃ t f, BitProgram.Trace (program k) t (BitProgram.initial (program k) bits)
        (StructuredProgram.State.withPC f none) ∧
        f.stacks (program k).outputStack = Encoding.encodeCNF (formula k b bits) ∧
        t ≤ C * (b+1)^d := by
  obtain ⟨C,d,hbound⟩ := DigitWireCall.budget_side (DigitWireCall.withSide (body k))
  refine ⟨C,d,?_⟩
  intro b bits hlength
  obtain ⟨t,f,ht,hout,dt⟩ := DigitWireCall.kernel_trace
    (DigitWireCall.withSide (body k)).kernel bits
  rw [hlength] at dt
  exact ⟨t,f,ht,(hout.trans (DigitWireCall.withSide_eval (body k) bits b hlength)).trans
    (body_eval k b hk bits),dt.trans (hbound b)⟩

theorem encoder_exists (k : ℕ) (hk : 0 < k) :
    Nonempty (DigitDecisionInterface.Encoder k) := by
  obtain ⟨C,d,hsource⟩ := program_trace k hk
  exact ⟨pack hk (program k) C d hsource⟩

end Sudoku.Frontier.DigitWire

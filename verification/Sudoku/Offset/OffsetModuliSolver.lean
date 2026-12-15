import Sudoku.Offset.OffsetModuliLeaf
import Sudoku.Offset.OffsetModuliSumsFast
import Sudoku.Offset.OffsetPreSolver

/-! Primitive runtime transfer for bounded modular joins. No work
counter from the determinant recursion is used for this transfer. -/
namespace Sudoku.Frontier.OffsetModuli
open Offset OffsetPre Filter Asymptotics NativeAlgebra OAI.Algorithms.SubexponentialSAT
open SimplexRate (target)
open SimplexSearch (ready)
open MachineSolverComparison (HaltsAfter worst)
open scoped Classical
noncomputable section

variable {good : ℕ → Prop} {T : ℕ → ℕ}

def Primitive : Prop :=
  ∃ M : Computation.PrimitiveMachine, ∃ out : Fin M.tapeCount, ∃ time : ∀ b, Board b → ℕ,
    (∀ b B, HaltsAfter M out B (time b B)) ∧
    ((fun b => Real.log ((worst time b:ℝ)+1)) =O[atTop] target) ∧
    ((fun b => Real.log ((worst time b:ℝ)+1)) =o[atTop]
      (fun b => CSPRate.exponent (4*b^4)))

/-- The input to the modular subprogram consists of the sparse candidate
word and a unary trial number. The layout and all scalar data must be
computed from that input. -/
theorem solver (fromCutoff : ∀ b, cutoff ≤ b → good b)
    (hready : ∀ b, good b → ready b) (budget : Budget target T)
    (ht : Small T (fun b => 2^(b^3))) (gate : Gate good T)
    {d : ∀ y : Live good, LayoutAt y} (prep : ∀ y, (d y).Prepared (allowed y))
    (join : Fast (fun q : Query good => T (side q.1)) input
      (fun q => encode (response q.1 (d q.1) q.2.val))) : OffsetBackend.Verified := by
  have ok (y : Live good) : ready (side y) := hready _ y.val.property.1
  have small : Small (fun y : Live good => T (side y)) (fun y => 2^((side y)^3)) :=
    ht.reindex side
  have ha := fast_primary (side_fast gate) ok small (d := d) (E := allowed) prep
  have hc := fast_secondary (side_fast gate) ok small (d := d) (E := allowed) prep
  exact OffsetPre.solver fromCutoff budget (leaf hready gate prep ha hc join)

/-- Use any alignment, site weights and matrix over the small ring with
the stated join identity. The default catalogue entry may vary with the
mask, including when the catalogue has only one element. -/
theorem solver_join (fromCutoff : ∀ b, cutoff ≤ b → good b)
    (hready : ∀ b, good b → ready b) (budget : Budget target T)
    (ht : Small T (fun b => 2^(b^3))) (gate : Gate good T)
    {d : ∀ y : Live good, LayoutAt y} (prep : ∀ y, (d y).Prepared (allowed y))
    (z : ∀ y : Live good, CatalogAt y.val)
    {I : Query good → Type} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    (active : ∀ q : Query good, Finset (SimplexCallRoot.pool (z q.1)).X)
    (t : ∀ q : Query good, ∀ x, (SimplexCallRoot.pool (z q.1)).OptionAt x →
      RingAt q.1 q.2.val)
    (A : ∀ q : Query good, SimplexCall.Pick (SimplexCallRoot.pool (z q.1)) →
      Matrix (I q ⊕ Empty) (I q ⊕ Empty) (RingAt q.1 q.2.val))
    (agree : ∀ q : Query good, response q.1 (d q.1) q.2.val =
      SimplexCall.join (W := SimplexCallRoot.pool (z q.1)) (active q) (t q) (A q) (A q))
    (join : Fast (fun q : Query good => T (side q.1)) input
      (fun q => encode (SimplexCall.join (W := SimplexCallRoot.pool (z q.1))
        (active q) (t q) (A q) (A q)))) : OffsetBackend.Verified :=
  solver fromCutoff hready budget ht gate prep (join.congr fun q => congrArg encode (agree q).symm)

end
end Sudoku.Frontier.OffsetModuli

import Sudoku.Offset.OffsetJobSize
import Sudoku.Offset.OffsetResidueModulus
import Sudoku.Offset.OffsetTower

/-! Executable scalar operations at every reachable state. The program
constructs the modulus from the board side and residue index. The level
table determines the nested coefficient dimensions at runtime. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section

private def recode {ι : Type} {B : ι → ℕ} {x : ι → Bits} {K : ι → Type}
    [∀ i, CommRing (K i)] (r : Scalar B x K) (rep : ∀ i, K i → Bits)
    (e : rep = r.rep) : Scalar B x K where
  rep := rep
  size := by rw [e]; exact r.size
  zero := by rw [e]; exact r.zero
  one := by rw [e]; exact r.one
  plus := by rw [e]; exact r.plus
  minus := by rw [e]; exact r.minus
  times := by rw [e]; exact r.times

namespace Job
variable {ι : Type} {s v : ι → ℕ} (a : ∀ i, Job (s i) (v i)) {x : ι → Bits}
  (hb : Fast (costAt a) x (fun i => unary (a i).p.b))
  (hj : Fast (costAt a) x (fun i => unary (a i).p.j))
  (hl : Fast (costAt a) x (fun i => unary (a i).hs.length))
  (ht : Fast (costAt a) x (fun i => vec (a i).hs.length (fun j => unary ((a i).hs.get j))))

include hb hj hl ht in
def scalar : Scalar (costAt a) x (fun i => (a i).K) := by
  have hf := Size.factorial hb (fun i => (a i).p.ready) (Size.small_cubic _)
  let r := Scalar.progression hf hj
  let t := r.tower (fun i => (a i).p.base) (fun i => (a i).hs) hl ht
    (fun i => (a i).hpos) (sizes a).overhead
  refine recode t (fun i => (a i).rep) ?_
  funext i z
  exact (a i).p.code_eq (a i).hs z

theorem scalar_rep : (scalar a hb hj hl ht).rep = fun i => (a i).rep := rfl

end Job
end
end Sudoku.Frontier.Offset.Runner

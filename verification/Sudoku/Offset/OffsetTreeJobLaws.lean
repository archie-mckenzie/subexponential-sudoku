import Sudoku.Offset.OffsetStoreLoad
import Sudoku.Offset.OffsetJobStepChild

/-! Four local operations on the materialized job arguments. The single
program for each operation must be uniform across interpolation depths,
site alphabets, rings and matrix shapes. -/
namespace Sudoku.Frontier.Offset.Runner
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

structure Laws : Prop where
  leaf : ∀ {ι : Type} {v : ι → ℕ} (a : Jobs (fun _ => 0) v),
    Fast (fee a) (fun i => (a i).arg) (fun i => (a i).out)
  arity : ∀ {ι : Type} {s v : ι → ℕ} (a : Jobs (fun i => s i+1) (fun i => v i+1)),
    Fast (fee a) (fun i => (a i).arg) (fun i => unary (Fintype.card (a i).Id))
  child : ∀ {ι : Type} {s v : ι → ℕ} (a : Jobs (fun i => s i+1) (fun i => v i+1)),
    Fast (fun j : Σ i, Fin (Fintype.card (a i).Id) => fee a j.1)
      (fun j => pair (a j.1).arg (unary j.2.val))
      (fun j => ((a j.1).child ((a j.1).children j.2)).arg)
  finish : ∀ {ι : Type} {s v : ι → ℕ} (a : Jobs (fun i => s i+1) (fun i => v i+1)),
    Fast (fee a)
      (fun i => pair (a i).arg (vec (Fintype.card (a i).Id)
        fun j => ((a i).child ((a i).children j)).out))
      (fun i => (a i).out)

end
end Sudoku.Frontier.Offset.Runner

import Sudoku.Offset.OffsetJobView

/-! A single-site choice used in the stored addresses and bordered rows.
All sites except the queried one take their fixed default values. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall
open scoped Classical
noncomputable section

def single (W : Pool) (a : W.X) (p : W.OptionAt a) : Pick W :=
  Function.update W.base a p

theorem single_apply (W : Pool) (a : W.X) (p : W.OptionAt a) :
    single W a p a = p := Function.update_self ..

end
end Sudoku.Frontier.Offset.Runner

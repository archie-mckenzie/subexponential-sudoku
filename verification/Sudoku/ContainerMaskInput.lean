import OAI.Algorithms.SubexponentialSAT.RecordPrograms

/-! The greedy stream stores reversed masks. The native record reader reverses
its frame payload, giving precisely the forward mask expected by compact
incidence scans. This theorem includes the actual reader instruction cost;
the surrounding record iterator separately pays for the outer list tag. -/

namespace Sudoku.ContainerMaskInput

open OAI.Algorithms.SubexponentialSAT
open StructuredCalls

variable {R S : ℕ}

theorem reader_eval (p : RecordPrograms.Ports R S) (base : State R S)
    (mask tail : List Bool) (tag present found : Bool) :
    Eval (RecordPrograms.reader p) (6 * mask.length + 4)
      (RecordPrograms.state p base tag present found (Encoding.frame mask.reverse ++ tail) [])
      (RecordPrograms.state p base false true found tail mask) := by
  simpa using RecordPrograms.reader_eval p base mask.reverse tail [] tag present found

end Sudoku.ContainerMaskInput

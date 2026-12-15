import Sudoku.Offset.OffsetSeedJob
import Sudoku.Offset.OffsetSeedRead
import Sudoku.Offset.OffsetSeedKernel
import Sudoku.Offset.OffsetSeedLocalRequest
import Sudoku.Offset.OffsetSeedAlign
import Sudoku.Offset.OffsetSeedMatrix
import Sudoku.Offset.OffsetSeedMatrixShape

/-! All root observations are computed by uniform bit programs. In
particular, a row query sees only one local catalogue index, and the
column query receives no catalogue indices at all. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize
open SimplexCallRoot (pool)
open scoped Classical
noncomputable section

variable (gate : G) (g : OffsetCatalog.Compiled)
    (d : ∀ y : Site, LayoutAt y) (prep : ∀ y, (d y).Prepared (allowed y))
    (tab : Local.access d)

include gate tab

theorem column :
    Fast (fun j : Local.RIndex => T j.1)
      (fun j => pair (input j.1) (Runner.pos (ei j.1.1) j.2))
      (fun j => let z := (route g d prep j.1).col j.2
                pair (Runner.pos (ef j.1.1) z.1) (Kernel.slot z.2)) := by
  have o := owner d tab
  have hw := readWord gate (q := fun j : Local.RIndex => j.1)
    (fun j => (d j.1.1).owner j.2) (Fast.refl o.1).fst o
  have hb := side_read gate
  exact Align.fast_column (T := T) (x := input) (b := b)
    (P := fun q => SimplexRateRoot.Pad 64 (k q) (b q))
    (u := fun q => u (k q)) (h := fun q => h (k q))
    (S := fun q => S 64 (k q)) (J := fun q => J (k q))
    (K := fun q => K 64 (k q)) (B := fun q => B 64 (k q) (b q))
    (H := fun q => SimplexRateRoot.load 64 (k q) (b q))
    (d := fun q => d q.1) (E := fun q => allowed q.1)
    (fun q => prep q.1) (fun q => ei q.1) (fun q => ef q.1) (countRows gate)
    (countF gate) (Size.h hb ok) (Size.S hb ok) (Size.J hb ok) (Size.small_box b ok) hw

omit tab in
theorem active :
    Fast (fun j : siteIndex => T j.1) siteInput
      (fun j => [Leaf.flag (W := pool (g.z j.1.1)) (route g d prep j.1).active j.2]) := by
  apply (Fast.const (readSite gate).1 [true]).congr
  intro j
  change [true] = [Leaf.flag (W := pool (g.z j.1.1)) Finset.univ j.2]
  simp [Leaf.flag]
  exact Finset.mem_univ _

variable (hw : Fast (fun j : Local.WIndex => T j.1)
    (fun j => pair (input j.1) (pair (Runner.pos (ex j.1.1) j.2.1)
      (Runner.pos (g.e j.1.1 j.2.1) j.2.2)))
    (fun j => (ring gate).rep j.1 ((job g d prep j.1).t j.2.1 j.2.2)))

include hw in
theorem data :
    Leaf.Data (ι := Test) (K := R) (I := fun q => rows q.1)
      (W := fun q => (plan g q).W) (ring gate)
      (fun q => (plan g q).ex) (fun q => (plan g q).eo) (fun q => ei q.1)
      (fun q => (route g d prep q).active) (fun q => (route g d prep q).site)
      (fun q => (job g d prep q).t) :=
  ⟨countSites gate, countRows gate, active gate g d prep, countOptions gate g,
    hw, owner d tab⟩

theorem selectedData :
    Leaf.MatrixData (ι := Test) (K := R) (I := fun q => rows q.1) (A := fun _ => Empty)
      (W := fun q => (plan g q).W) (ring gate)
      (fun q => (plan g q).eo) (fun q => ei q.1) (fun _ => empty)
      (fun q => (route g d prep q).site) (chosen g d prep) :=
  matrix (ι := Test) (W := fun q => (plan g q).W) (I := fun q => rows q.1)
    (K := R) (P := fun q => packs q.1) (F := fun q => tags q.1)
    (shape (side_read gate) ok) (inputs gate tab.toTables) (route g d prep)
    (fun q => (plan g q).eo) (fun q => ei q.1) (fun _ => empty) (chosen g d prep)
    (fit g d prep) (column gate g d prep tab) (request g d prep tab)

set_option maxHeartbeats 650000 in
def view : Runner.View (job g d prep) input where
  ring := ring gate
  rep := funext fun q => funext fun v => (rep gate q v).trans (code g q v).symm
  side := side_read gate
  modIndex := trial gate
  remaining := Size.depth (side_read gate)
  axes := Size.u (side_read gate) ok
  len := Fast.const (side_read gate).1 (unary 2)
  levels := levels gate
  countP := countP gate
  countF := countF gate
  kernel := inputs gate tab.toTables
  data := data gate g d prep tab hw
  left := selectedData gate g d prep tab
  right := selectedData gate g d prep tab
  words := words gate
  column := column gate g d prep tab
  request := request g d prep tab

end
end Sudoku.Frontier.Offset.Seed

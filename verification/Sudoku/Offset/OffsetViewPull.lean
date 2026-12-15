import Sudoku.Offset.OffsetJobView
import Sudoku.Offset.OffsetLeafPull
import Sudoku.Offset.OffsetKernelPull

/-! Reuse a call description when its input is embedded in a larger
word. Each auxiliary query preserves its arguments while changing the
common context. -/
namespace Sudoku.Frontier.Offset.Runner.View

noncomputable section
set_option maxHeartbeats 170000
set_option maxRecDepth 600
attribute [local irreducible] Size.T Plan.code
variable {ι κ : Type} {s v : ι → ℕ} {a : Jobs s v} {x : ι → Bits}

private theorem carry {B : ι → ℕ} {y z w : ι → Bits} (h : Fast B y x)
    (g : Fast B (fun i => pair (x i) (z i)) w) :
    Fast B (fun i => pair (y i) (z i)) w := by
  have sz : Small B (fun i => (z i).length) := g.1.mono fun i => by
    rw [pair_length]
    exact Nat.le_add_left _ _
  have inp := Fast.refl (h.1.pair sz)
  exact ((inp.fst.trans h).pair inp.snd).trans g

private theorem query {B : ι → ℕ} {y : κ → Bits} (f : κ → ι)
    (hy : Fast (B ∘ f) y (x ∘ f)) (A : ι → Type) (z w : ∀ i, A i → Bits)
    (g : Fast (fun j : Σ i, A i => B j.1)
      (fun j => pair (x j.1) (z j.1 j.2)) (fun j => w j.1 j.2)) :
    Fast (fun j : Σ i, A (f i) => B (f j.1))
      (fun j => pair (y j.1) (z (f j.1) j.2)) (fun j => w (f j.1) j.2) := by
  let L := Σ i, A (f i)
  exact carry (ι := L) (B := fun j : L => B (f j.1)) (x := fun j : L => x (f j.1))
    (y := fun j => y j.1) (z := fun j => z (f j.1) j.2) (w := fun j => w (f j.1) j.2)
    (hy.reindex fun j : L => j.1) (g.reindex fun j : L => ⟨f j.1,j.2⟩)

attribute [local irreducible] Fast Small

def pull (h : View a x) (f : κ → ι) {y : κ → Bits} (hy : Fast (fee a ∘ f) y (x ∘ f)) :
    View (s := fun j => s (f j)) (v := fun j => v (f j)) (fun j => a (f j)) y where
  ring := h.ring.pull f hy
  rep := funext fun j => congrFun h.rep (f j)
  side := hy.trans (h.side.reindex f)
  modIndex := hy.trans (h.modIndex.reindex f)
  remaining := hy.trans (h.remaining.reindex f)
  axes := hy.trans (h.axes.reindex f)
  len := hy.trans (h.len.reindex f)
  levels := hy.trans (h.levels.reindex f)
  countP := hy.trans (h.countP.reindex f)
  countF := hy.trans (h.countF.reindex f)
  kernel := Kernel.Inputs.pull (B := fee a) (x := x)
    (K := fun i => (a i).K) (P := fun i => (a i).p.P) (F := fun i => (a i).p.F)
    (u := v) (h := fun i => SimplexSize.h (a i).p.k)
    (r := h.ring) (p := packets a) (f := tags a) (d := fun i => (a i).d)
    h.kernel f hy
  data := Leaf.Data.pull (B := fee a) (x := x) (K := fun i => (a i).K)
    (W := fun i => (a i).p.W) (I := fun i => (a i).I) (r := h.ring)
    (ex := fun i => (a i).p.ex) (eo := fun i => (a i).p.eo) (ei := fun i => (a i).ei)
    (s := fun i => (a i).route.active) (site := fun i => (a i).route.site) (t := fun i => (a i).t)
    h.data f hy
  left := Leaf.MatrixData.pull (B := fee a) (x := x) (K := fun i => (a i).K)
    (W := fun i => (a i).p.W) (I := fun i => (a i).I) (A := fun i => (a i).A) (r := h.ring)
    (eo := fun i => (a i).p.eo) (ei := fun i => (a i).ei) (ea := fun i => (a i).ea)
    (site := fun i => (a i).route.site) (M := fun i => (a i).L)
    h.left f hy
  right := Leaf.MatrixData.pull (B := fee a) (x := x) (K := fun i => (a i).K)
    (W := fun i => (a i).p.W) (I := fun i => (a i).I) (A := fun i => (a i).D) (r := h.ring)
    (eo := fun i => (a i).p.eo) (ei := fun i => (a i).ei) (ea := fun i => (a i).ed)
    (site := fun i => (a i).route.site) (M := fun i => (a i).R)
    h.right f hy
  words := query f hy (fun i => (a i).p.W.X)
    (fun i => pos (a i).p.ex) (fun i j => Kernel.word ((a i).route.word j)) h.words
  column := query f hy (fun i => (a i).I)
    (fun i => pos (a i).ei) (fun i j =>
      let z := (a i).route.col j
      pair (tags a i z.1) (Kernel.slot z.2)) h.column
  request := query f hy (fun i => SimplexCall.Pick (a i).p.W × (a i).I)
    (fun i j => pair (pos (a i).ei j.2)
      (pos ((a i).p.eo ((a i).route.site j.2)) (j.1 ((a i).route.site j.2))))
    (fun i j =>
      let z := (a i).route.addr j.1 j.2
      pair (packets a i z.1) (Kernel.slot z.2)) h.request

end
end Sudoku.Frontier.Offset.Runner.View

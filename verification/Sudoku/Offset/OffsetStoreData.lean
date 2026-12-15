import Sudoku.Offset.OffsetJobSize
import Sudoku.Offset.OffsetStoreBase
import Sudoku.Offset.OffsetStoreNested

/-! Materializing the site-local choices and weights. The ragged weight
table has one row per site. It stores the options of that site alone. -/
namespace Sudoku.Frontier.Offset.Runner
open Store Fintype
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option Elab.async false

namespace Job
variable {s v : ℕ} (a : Job s v)

def active (z : a.p.W.X) := [Leaf.flag (W := a.p.W) a.route.active z]
def options (z : a.p.W.X) := unary (card (a.p.W.OptionAt z))
def weight (z : a.p.W.X) (p : a.p.W.OptionAt z) := a.rep (a.t z p)
def owner (i : a.I) := key a.p.ex (a.route.site i)

def sites : Bits :=
  pair (pair (unary (card a.p.W.X)) (unary (card a.I)))
    (pair (pair (box a.p.ex a.active) (box a.p.ex a.options))
      (pair (nested a.p.ex a.p.eo a.weight) (box a.ei a.owner)))
end Job

variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits}
theorem View.save_sites {a : Jobs s v} (h : View a x) :
    Fast (fee a) x (fun i => (a i).sites) := by
  have active := save (fun i => (a i).p.ex) (fun i => (a i).active) h.data.count h.data.active
  have opts := save (fun i => (a i).p.ex) (fun i => (a i).options) h.data.count h.data.options
  have owner := save (fun i => (a i).ei) (fun i => (a i).owner) h.data.dim h.data.owner
  have wt := h.data.weights
  rw [h.rep] at wt
  have weights := saveNested (fun i => (a i).p.ex) (fun i => (a i).p.eo)
    (fun i => (a i).weight) h.data.count h.data.options wt
  exact (h.data.count.pair h.data.dim).pair ((active.pair opts).pair (weights.pair owner))

namespace Job
theorem small_sites (a : Jobs s v) : Small (fee a) (fun i => (a i).sites.length) := by
  have sz := sizes a
  have ac := boxLen (fun i => (a i).p.ex) (fun i => (a i).active) sz.cardX (.const _ 1)
  have opts := boxLen (fun i => (a i).p.ex) (fun i => (a i).options) sz.cardX (smallUnary sz.options)
  have own := boxLen (fun i => (a i).ei) (fun i => (a i).owner) sz.cardI
    ((keyLen (fun i => (a i).p.ex) sz.cardX).reindex
      fun j : Rows a => ⟨j.1,(a j.1).route.site j.2⟩)
  have wt := nestedLen (fun i => (a i).p.ex) (fun i => (a i).p.eo) (fun i => (a i).weight)
    sz.cardX sz.options (sz.rep.reindex fun j : Leaf.AskOpt (fun i => (a i).p.W) =>
      ⟨j.1,(a j.1).t j.2.1 j.2.2⟩)
  exact ((smallUnary sz.cardX).pair (smallUnary sz.cardI)).pair ((ac.pair opts).pair (wt.pair own))

theorem read_sites {a : Jobs s v} (f : Fast (fee a) x (fun i => (a i).sites))
    (r : Scalar (fee a) x (fun i => (a i).K)) (hr : r.rep = fun i => (a i).rep) :
    Leaf.Data r (fun i => (a i).p.ex) (fun i => (a i).p.eo) (fun i => (a i).ei)
      (fun i => (a i).route.active) (fun i => (a i).route.site) (fun i => (a i).t) := by
  unfold sites at f
  have sz := sizes a
  refine ⟨f.fst.fst, f.fst.snd, ?_, ?_, ?_, ?_⟩
  · exact load (fun i => (a i).p.ex) (fun i => (a i).active) sz.cardX f.snd.fst.fst
  · exact load (fun i => (a i).p.ex) (fun i => (a i).options) sz.cardX f.snd.fst.snd
  · rw [hr]
    exact loadNested (fun i => (a i).p.ex) (fun i => (a i).p.eo) (fun i => (a i).weight)
      sz.cardX sz.options f.snd.snd.fst
  · exact load (fun i => (a i).ei) (fun i => (a i).owner) sz.cardI f.snd.snd.snd

end Job
end
end Sudoku.Frontier.Offset.Runner

import Sudoku.Offset.OffsetStoreRouteDef
/-! Size of a routed table built from local choices. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall SimplexTaperPacket SimplexTaperShellPoly Fintype
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option maxHeartbeats 150000
set_option Elab.async false
namespace Job
private theorem smWord {ι : Type} {B v : ι → ℕ} (hv : Small B v)
    (w : ∀ i, Word (v i)) : Small B (fun i => (Kernel.word (w i)).length) :=
  Small.vec (fun i j => [w i j]) hv (.const _ 1)

private theorem smSlot {ι : Type} {B v h S J : ι → ℕ} (hv : Small B v)
    (hh : Small B h) (hS : Small B S) (z : ∀ i, Slot (v i) (h i) (S i) (J i)) :
    Small B (fun i => (Kernel.slot (z i)).length) := by
  have m : Small (fun p : Σ i, Fin (h i) => B p.1)
      (fun p => (unary (powers (z p.1).2 p.2)).length) := by
    simp only [unary_length]
    refine (hS.reindex (fun j : Σ i, Fin (h i) => j.1)).mono ?_
    intro j
    exact (Finset.single_le_sum (f := fun l => powers (z j.1).2 l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.2)).trans
        ((Nat.le_add_left _ _).trans_eq (power_total (z j.1).2))
  exact (smWord hv (fun i => (z i).1)).pair (Small.vec
    (fun i j => unary (powers (z i).2 j)) hh m)

private theorem smPos {ι : Type} {B : ι → ℕ} {Y : ι → Type} [∀ i, Fintype (Y i)]
    (hc : Small B (fun i => card (Y i))) (e : ∀ i, Enum (Y i)) (u : ∀ i, Y i) :
    Small B (fun i => (pos (e i) (u i)).length) := by
  simp only [pos,unary_length]
  exact hc.mono fun i => ((e i).symm (u i)).isLt.le

variable {ι : Type} {s v : ι → ℕ} (a : Jobs s v)

private abbrev NumRow := Σ i, Fin (card (a i).I)
private abbrev NumChoice := Σ j : NumRow a, Fin ((a j.1).choicesAt j.2)
private def atSite (j : NumRow a) : Σ i, (a i).p.W.X := ⟨j.1, (a j.1).rowSite j.2⟩

private theorem smallWords :
    Small (fee a) (fun i => (vec (card (a i).p.W.X) (a i).wordAt).length) := by
  have b := sizes a
  exact Small.vec (fun i => (a i).wordAt) b.cardX
    (smWord (b.v.reindex (fun j : Σ i, Fin (card (a i).p.W.X) => j.1))
      (fun j => (a j.1).route.word ((a j.1).p.ex j.2)))

private theorem smallColumns :
    Small (fee a) (fun i => (vec (card (a i).I) (a i).columnAt).length) := by
  have b := sizes a
  let π := fun j : NumRow a => j.1
  let z := fun j : NumRow a => (a j.1).route.col ((a j.1).ei j.2)
  have pi := smPos (Y := fun j : NumRow a => (a j.1).p.F)
    (b.cardF.reindex π) (fun j => (a j.1).p.ef) (fun j => (z j).1)
  have si := smSlot (J := fun j : NumRow a => SimplexSize.J (a j.1).p.k)
    (b.v.reindex π) (b.h.reindex π) (b.S.reindex π) (fun j => (z j).2)
  exact Small.vec (fun i => (a i).columnAt) b.cardI (pi.pair si)

private theorem smallRequests :
    Small (fee a) (fun i => (vec (card (a i).I) (a i).optionsAt).length) := by
  have b := sizes a
  let π := fun j : NumChoice a => j.1.1
  let z := fun j : NumChoice a =>
    let u := (a (π j)).rowSite j.1.2
    (a (π j)).route.addr (single (a (π j)).p.W u ((a (π j)).p.eo u j.2)) ((a (π j)).ei j.1.2)
  have pi := smPos (Y := fun j : NumChoice a => (a (π j)).p.P)
    (b.cardP.reindex π) (fun j => (a (π j)).p.ep) (fun j => (z j).1)
  have si := smSlot (J := fun j : NumChoice a => SimplexSize.J (a (π j)).p.k)
    (b.v.reindex π) (b.h.reindex π) (b.S.reindex π) (fun j => (z j).2)
  exact Small.vec (fun i => (a i).optionsAt) b.cardI
    (Small.vec (fun j : NumRow a => (a j.1).packetAt j.2)
      (b.options.reindex (atSite a)) (pi.pair si))

theorem small_routing : Small (fee a) (fun i => (a i).routing.length) :=
  (smallWords a).pair ((smallColumns a).pair (smallRequests a))
end Job
end
end Sudoku.Frontier.Offset.Runner

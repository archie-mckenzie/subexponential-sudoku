import Sudoku.Offset.OffsetKernelIndexED
import Sudoku.Offset.OffsetKernelSlack
import Sudoku.Offset.OffsetNatBits

/-! Computing direction labels and costs from ranks. Inputs to these
programs carry only physical encodings and ordinary numeric parameters. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexCall
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {P F : ι → Type} [∀ i, Fintype (P i)] [∀ i, Fintype (F i)]
    {u h S J R k : ι → ℕ}

def Domain.rank (ep : ∀ i, Fin (Fintype.card (P i)) ≃ P i)
    (hp : Num B x (fun i => Fintype.card (P i))) : Domain B x P where
  rep i a := unary ((ep i).symm a).val
  inj i := by
    intro a b e
    exact (ep i).symm.injective (Fin.ext (by simpa using congrArg List.length e))
  enum := ep
  card := hp
  atIdx := (ctxIdx hp).congr fun j => by simp

section
variable (hu : Num B x u) (hh : Num B x h) (hS : Num B x S) (hJ : Num B x J)
    (su : Small B (fun i => 2^u i)) (ss : Small B (fun i => 2^S i))
    (sh : Small B (fun i => (S i+1)^h i))

def strips (hk : Num B x k) :
    Domain B x (fun i => ↥(slotStrip (u i) (h i) (S i) (J i) (k i))) := by
  let s : Shape B x u h S J J :=
    ⟨hu,hh,hS,hJ,hJ,ss,slots hu hh hS hJ su sh,fun _ => rfl⟩
  let I := Σ i, Slots u h S J i
  let π := fun j : I => j.1
  let y := fun j : I => pair (x j.1) (s.dom.rep j.1 j.2)
  have t : Fast (B ∘ π) y y := Fast.refl ((hu.1.reindex π).pair s.dom.size)
  have w := slack (a := fun j : I => j.2) (s.pull π t.fst) t.snd
  let p i := inStrip (u i) (h i) (S i) (J i) (k i)
  have ok : Fast (B ∘ π) y (fun j => [p j.1 j.2]) :=
    w.natEq (t.fst.trans (hk.reindex π))
  exact (s.dom.filter p ok).transport
    (fun i => stripIso (u i) (h i) (S i) (J i) (k i))
    (fun _ z => slot z.val) (fun _ _ => rfl)
end

def directions (dp : Domain B x P) (df : Domain B x F)
    (hu : Num B x u) (hh : Num B x h) (hS : Num B x S) (hJ : Num B x J)
    (su : Small B (fun i => 2^u i)) (ss : Small B (fun i => 2^S i))
    (sh : Small B (fun i => (S i+1)^h i)) : Domain B x (Dir P F u h S J) :=
  let top := df.product (strips hu hh hS hJ su ss sh (k := fun _ => 0) (Fast.const hu.1 (unary 0)))
  let bot := dp.product (strips hu hh hS hJ su ss sh hJ)
  let late := df.product (slots hu hh hS hJ su sh)
  (top.sum bot).sum late

theorem directions_rep (dp : Domain B x P) (df : Domain B x F)
    (hu : Num B x u) (hh : Num B x h) (hS : Num B x S) (hJ : Num B x J)
    (su : Small B (fun i => 2^u i)) (ss : Small B (fun i => 2^S i))
    (sh : Small B (fun i => (S i+1)^h i)) (i : ι) (a : Dir P F u h S J i) :
    (directions dp df hu hh hS hJ su ss sh).rep i a = direction (dp.rep i) (df.rep i) a := by
  rcases a with ((⟨_,_⟩|⟨_,_⟩)|⟨_,_⟩) <;> rfl

section Rank
variable (ep : ∀ i, Fin (Fintype.card (P i)) ≃ P i)
    (ef : ∀ i, Fin (Fintype.card (F i)) ≃ F i)
    (hp : Num B x (fun i => Fintype.card (P i))) (hf : Num B x (fun i => Fintype.card (F i)))
    (hu : Num B x u) (hh : Num B x h) (hS : Num B x S) (hJ : Num B x J)
    (su : Small B (fun i => 2^u i)) (ss : Small B (fun i => 2^S i))
    (sh : Small B (fun i => (S i+1)^h i))

include ep ef hp hf hu hh hS hJ su ss sh

theorem edCard : Num B x (fun i => Fintype.card (Dir P F u h S J i)) :=
  (directions (Domain.rank ep hp) (Domain.rank ef hf) hu hh hS hJ su ss sh).card

theorem edEntry {z : ∀ i, Fin (Fintype.card (Dir P F u h S J i))} (hz : Idx B x z) :
    Fast B x (fun i => direction (fun p => unary ((ep i).symm p).val)
      (fun f => unary ((ef i).symm f).val) (ed (ep i) (ef i) (u i) (h i) (S i) (J i) (z i))) := by
  let dp := Domain.rank ep hp
  let df := Domain.rank ef hf
  let d := directions dp df hu hh hS hJ su ss sh
  exact (((Fast.refl hz.1).pair hz).trans (d.atIdx.reindex fun i => ⟨i,z i⟩)).congr
    (fun i => directions_rep dp df hu hh hS hJ su ss sh i (d.enum i (z i)))

omit ep ef hp hf hu hh hS hJ su ss sh [∀ i, Fintype (P i)] [∀ i, Fintype (F i)] in
private theorem firstCost {A C : Type} {v m s j : ℕ} (p : A → Bits) (f : C → Bits)
    (r : ℕ) (a : Directions A C v m s j) :
    (if (direction p f a)[0]?.getD false then unary r else unary 1) = unary (cost r a) := by
  rcases a with ((⟨_,_⟩|⟨_,_⟩)|⟨_,_⟩) <;> rfl

theorem edCost (hR : Num B x R) {z : ∀ i, Fin (Fintype.card (Dir P F u h S J i))}
    (hz : Idx B x z) :
    Num B x (fun i => cost (R i) (ed (ep i) (ef i) (u i) (h i) (S i) (J i) (z i))) := by
  have a := edEntry ep ef hp hf hu hh hS hJ su ss sh (z := z) hz
  have g := a.bit (n := fun _ => 0) (Fast.const a.1 (unary 0))
  exact (g.cond hR (Fast.const g.1 (unary 1))).congr fun _ => firstCost _ _ _ _
end Rank

end
end Sudoku.Frontier.Offset.Kernel

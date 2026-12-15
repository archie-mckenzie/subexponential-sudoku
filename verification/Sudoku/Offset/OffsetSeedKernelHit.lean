import Sudoku.Offset.OffsetTest
import Sudoku.Offset.OffsetTab
import Sudoku.Offset.OffsetLayoutData
import Sudoku.Offset.OffsetLayoutPacketFast

/-! A packet can admit more than one response. Test the tag against the
image of all requests by scanning the target and owner coordinates. -/
namespace Sudoku.Frontier.Offset.Seed
open SimplexOffset SimplexOffsetPacking SimplexOffsetBits Layout
open scoped Classical
noncomputable section

def tagBits {K D : ℕ} (a : Fin K × Fin D) : Bits :=
  pair (unary a.1.val) (unary a.2.val)

private theorem unary_inj {m : ℕ} {a b : Fin m} (h : unary a.val = unary b.val) : a = b :=
  Fin.ext (by simpa using congrArg List.length h)

private theorem packet_inj {u K H : ℕ} :
    Function.Injective (@packetBits u K H) := by
  intro r s e
  obtain ⟨a,b⟩ := Kernel.pair_inj e
  obtain ⟨l,t⟩ := Kernel.pair_inj b
  exact Prod.ext (Kernel.word_inj a) (Prod.ext (unary_inj l) (unary_inj t))

private theorem tag_inj {K D : ℕ} : Function.Injective (@tagBits K D) := by
  intro r s e
  obtain ⟨a,b⟩ := Kernel.pair_inj e
  exact Prod.ext (unary_inj a) (unary_inj b)

section
variable {b p u K D H : ℕ} {A : Type}
    (d : Routing (Rows b p) A u K D H)
    (P : Packet (Word u) K H) (F : Fin K × Fin D)

private abbrev possible (i : Fin (b^4+p)) (a : Fin (2^u)) :=
  Kernel.wordEquiv u a ∈ d.owners ((idx b p).symm i)

private def matchAt (i : Fin (b^4+p)) (a : Fin (2^u)) : Bool :=
  if h : possible d i a then
    let r : Request d.owners := ⟨(idx b p).symm i,Kernel.wordEquiv u a,h⟩
    decide (d.packet r = P ∧ ((d.f r.1).1.2,(d.f r.1).2) = F)
  else false

private theorem req_eq {t t' : Rows b p} {v v' : Word u}
    {h : v ∈ d.owners t} {h' : v' ∈ d.owners t'} (ht : t = t') (hv : v = v') :
    (⟨t,v,h⟩ : Request d.owners) = ⟨t',v',h'⟩ := by
  subst t' v'
  rfl

private theorem hit_iff :
    d.layout.hit P F ↔ ∃ i a, matchAt d P F i a = true := by
  constructor
  · rintro ⟨⟨t,v,hv⟩,hp,hf⟩
    refine ⟨idx b p t,(Kernel.wordEquiv u).symm v,?_⟩
    have hr : possible d (idx b p t) ((Kernel.wordEquiv u).symm v) := by
      simpa only [possible,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hv
    have eq : (⟨(idx b p).symm (idx b p t),Kernel.wordEquiv u ((Kernel.wordEquiv u).symm v),
        hr⟩ : Request d.owners) = ⟨t,v,hv⟩ := by
      exact req_eq d (Equiv.symm_apply_apply ..) (Equiv.apply_symm_apply ..)
    rw [matchAt,dite_eq_left hr,eq,decide_eq_true_eq]
    exact ⟨hp,hf⟩
  · rintro ⟨i,a,e⟩
    unfold matchAt at e
    split at e
    next h =>
      exact ⟨⟨_,_,h⟩,of_decide_eq_true e⟩
    contradiction
end

variable {ι : Type} {T b p u K D H : ι → ℕ} {x : ι → Bits} {A : ι → Type}
  [∀ i, DecidableEq (A i)]
  {d : ∀ i, Routing (Rows (b i) (p i)) (A i) (u i) (K i) (D i) (H i)}
  {P : ∀ i, Packet (Word (u i)) (K i) (H i)}
  {F : ∀ i, Fin (K i) × Fin (D i)}

private theorem fastMatch {r : ∀ i, Fin (b i^4+p i)} {a : ∀ i, Fin (2^u i)}
    (tab : Tables T x d)
    (hK : Fast T x (fun i => unary (K i)))
    (hn : Fast T x (fun i => unary (b i^4+p i)))
    (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hp : Fast T x (fun i => packetBits (P i)))
    (hf : Fast T x (fun i => tagBits (F i)))
    (hr : Fast T x (fun i => unary (r i).val))
    (ha : Fast T x (fun i => unary (a i).val)) :
    Fast T x (fun i => [matchAt (d i) (P i) (F i) (r i) (a i)]) := by
  have g : Fast T x (fun i => [decide (possible (d i) (r i) (a i))]) :=
    (tab.owners.get (j := r) hr).get (j := a) ha
  apply Fast.test g
  · let I := {i : ι // decide (possible (d i) (r i) (a i)) = true}
    let π : I → ι := Subtype.val
    let req : ∀ j : I, Request (d (π j)).owners := fun j =>
      ⟨(idx _ _).symm (r (π j)),Kernel.wordEquiv _ (a (π j)),of_decide_eq_true j.property⟩
    have p := fastPacket (fun j : I => idx (b (π j)) (p (π j))) (fun j => d (π j))
      req (fun j => tab.token _ _) (hK.reindex π) (hn.reindex π) (hu.reindex π)
      (hw.reindex π) (tab.position.reindex π) (tab.coord.reindex π) (tab.owners.reindex π)
      ((hr.reindex π).congr fun j => by simp only [req,Function.comp_apply,Equiv.apply_symm_apply])
      ((Kernel.atWord hu hw.small (v := a) ha).reindex π)
    have tag := (tab.position.get (j := r) hr).snd
    apply ((p.eq (hp.reindex π)).and ((tag.eq hf).reindex π)).congr
    intro j
    congr 1
    apply Bool.eq_iff_iff.mpr
    have e := of_decide_eq_true j.property
    simp only [Function.comp_apply,π,matchAt,e,dite_eq_left,decide_eq_true_eq,
      Bool.and_eq_true,packet_inj.eq_iff]
    exact and_congr_right fun _ => ⟨fun h => tag_inj h, congrArg tagBits⟩
  · apply (Fast.const (g.1.reindex Subtype.val) [false]).congr
    intro j
    have e := of_decide_eq_false j.property
    simp only [Function.comp_apply,matchAt,dite_eq_right e]

private theorem matchRow {r : ∀ i, Fin (b i^4+p i)}
    (tab : Tables T x d)
    (hK : Fast T x (fun i => unary (K i)))
    (hn : Fast T x (fun i => unary (b i^4+p i)))
    (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hp : Fast T x (fun i => packetBits (P i)))
    (hf : Fast T x (fun i => tagBits (F i)))
    (hr : Fast T x (fun i => unary (r i).val)) :
    Fast T x (fun i => [decide (∃ a, matchAt (d i) (P i) (F i) (r i) a = true)]) := by
  let π := fun j : Σ i, Fin (2^u i) => j.1
  have t := Layout.row hw
  apply Fast.anyFin (fun i => matchAt (d i) (P i) (F i) (r i)) hw
  exact fastMatch (r := fun j => r (π j)) (a := fun j => j.2) (P := fun j => P (π j))
    (F := fun j => F (π j)) ((tab.reindex π).change t.fst) (t.fst.trans (hK.reindex π))
    (t.fst.trans (hn.reindex π)) (t.fst.trans (hu.reindex π)) (t.fst.trans (hw.reindex π))
    (t.fst.trans (hp.reindex π)) (t.fst.trans (hf.reindex π)) (t.fst.trans (hr.reindex π)) t.snd

theorem fastHit
    (tab : Tables T x d)
    (hK : Fast T x (fun i => unary (K i)))
    (hn : Fast T x (fun i => unary (b i^4+p i)))
    (hu : Fast T x (fun i => unary (u i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hp : Fast T x (fun i => packetBits (P i)))
    (hf : Fast T x (fun i => tagBits (F i))) :
    Fast T x (fun i => [decide ((d i).layout.hit (P i) (F i))]) := by
  let π := fun j : Σ i, Fin (b i^4+p i) => j.1
  have t := Layout.row hn
  have r := matchRow (r := fun j => j.2) (P := fun j => P (π j))
    (F := fun j => F (π j)) ((tab.reindex π).change t.fst) (t.fst.trans (hK.reindex π))
    (t.fst.trans (hn.reindex π)) (t.fst.trans (hu.reindex π)) (t.fst.trans (hw.reindex π))
    (t.fst.trans (hp.reindex π)) (t.fst.trans (hf.reindex π)) t.snd
  apply (Fast.anyFin (fun i j => decide (∃ a, matchAt (d i) (P i) (F i) j a = true)) hn r).congr
  intro i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,hit_iff]

end
end Sudoku.Frontier.Offset.Seed

import Sudoku.Offset.OffsetDetArray

/-! A division-free pivot operation. It computes the geometric inverse in
the ambient ring and produces the updated square along with the running
product of pivots. -/
namespace Sudoku.Frontier.Offset.Scalar
open SimplexJetDet

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n H : ι → ℕ}
  {K : ι → Type} [∀ i, CommRing (K i)]
variable (r : Scalar B x K)

theorem geometricFast {a : ∀ i, K i} (ha : r.Has a)
    (hh : Fast B x (fun i => unary (H i))) :
    r.Has (fun i => (geometric (a i) (H i)).1) := by
  let s i j := r.rep i (geometric (a i) j).1
  apply Fast.iter s hh r.zero
  let I := Σ i, Fin (H i)
  let π : I → ι := Sigma.fst
  let y := fun j : I => pair (x j.1) (pair (unary j.2.val) (s j.1 j.2.val))
  have hi : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (hh.small.reindex π).mono fun j => j.2.isLt.le
  have ht : Small (B ∘ π) (fun j => (s j.1 j.2.val).length) :=
    r.size.reindex fun j : I => ⟨j.1,(geometric (a j.1) j.2.val).1⟩
  have idy : Fast (B ∘ π) y y := Fast.refl ((ha.1.reindex π).pair (hi.pair ht))
  let p := r.pull π idy.fst
  have hp : p.Has (fun j => a j.1) := idy.fst.trans (ha.reindex π)
  have hq : p.Has (fun j => (geometric (a j.1) j.2.val).1) := idy.snd.snd
  exact (p.sub (a := fun _ => 1) p.one (p.mul hp hq)).congr fun j => by
    simp only [s,geometric]; rfl

theorem updateFast {z q : ∀ i, K i} (hz : r.Has z) (hq : r.Has q)
    (M : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => matBits (r.rep i) (M i))) :
    Fast B x (fun i => matBits (r.rep i) (update (z i) (q i) (M i))) := by
  apply Fast.matrix _ _ hn
  intro κ f y u v h hu hv
  let p := r.pull f h
  have H : Fast (B ∘ f) y (fun j => matBits (r.rep (f j)) (M (f j))) :=
    h.trans (hm.reindex f)
  have hz' : p.Has (fun j => z (f j)) := h.trans (hz.reindex f)
  have hq' : p.Has (fun j => q (f j)) := h.trans (hq.reindex f)
  have get (a b : ∀ j, Fin (n (f j)+1))
      (ha : Fast (B ∘ f) y (fun j => unary (a j).val))
      (hb : Fast (B ∘ f) y (fun j => unary (b j).val)) :
      p.Has (fun j => M (f j) (a j) (b j)) :=
    Fast.matGet (M := fun j => M (f j)) (e := fun j => r.rep (f j))
      (u := a) (v := b) H ha hb
  have zero := Fast.const h.1 (unary 0)
  have hu' := hu.add (Fast.const h.1 (unary 1))
  have hv' := hv.add (Fast.const h.1 (unary 1))
  have a := get (fun j => (u j).succ) (fun j => (v j).succ) hu' hv'
  have b := get (fun j => (u j).succ) (fun _ => 0) hu' zero
  have c := get (fun _ => 0) (fun j => (v j).succ) zero hv'
  exact p.sub a (p.mul (p.mul (p.mul hz' b) hq') c)

theorem pivotFast {z a : ∀ i, K i} (hz : r.Has z) (ha : r.Has a)
    (hh : Fast B x (fun i => unary (H i)))
    (M : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) (K i))
    (hn : Fast B x (fun i => unary (n i)))
    (hm : Fast B x (fun i => matBits (r.rep i) (M i))) :
    Fast B x (fun i =>
      pair (r.rep i (a i * (1 + z i * M i 0 0)))
        (matBits (r.rep i) (update (z i) (geometric (z i * M i 0 0) (H i)).1 (M i)))) := by
  have zero := Fast.const hz.1 (unary 0)
  have htop : r.Has (fun i => M i 0 0) :=
    Fast.matGet (e := r.rep) (M := M) (u := fun _ => 0) (v := fun _ => 0) hm zero zero
  have hp := r.mul hz htop
  have hq := r.geometricFast hp hh
  exact (r.mul ha (r.add (a := fun _ => 1) r.one hp)).pair (r.updateFast hz hq M hn hm)

end Sudoku.Frontier.Offset.Scalar

import Sudoku.Offset.OffsetHermiteImage
import Sudoku.Offset.OffsetHermiteMove
import Sudoku.Offset.OffsetHermiteMotion

/-! The moving translation uses a mask for the desired group, so it
doesn't require an encoding or enumeration of subtypes. -/
namespace Sudoku.Frontier.Offset.Hermite
open Polynomial SimplexJets OffsetModuli
noncomputable section

section
variable {A : Type} [CommRing A] {n u j : ℕ}

def recip (A : Type) [CommRing A] {n : ℕ} (m : ℕ) (k : Fin n) :=
  Node.invNat A m (k.val + 1)

def slide (m R : ℕ) (keep : Fin n → Bool) (val : Fin n → A) (old : A) : A[X] :=
  move (point A) R keep (dinv A m) (recip A m) val old

theorem slide_spec (φ : ZMod (modulus u j) →+* A) (hv : n ≤ u) {R : ℕ}
    (hr : 0 < R) (keep : Fin n → Bool) (val : Fin n → A) (old : A) :
    let p := slide (modulus u j) R keep val old
    p.natDegree ≤ R * (Finset.univ.filter fun i => keep i = true).card ∧
    p.eval 0 = old ∧ ∀ i, keep i = true → (X - C (point A i))^R ∣ p - C (val i) :=
  move_spec _ _ keep _ _ val old hr (dinv_spec φ hv)
    (fun k => Node.invNat_spec φ (Nat.succ_pos _) (k.isLt.trans_le hv))

theorem slide_flat (φ : ZMod (modulus u j) →+* A) (hv : n ≤ u) {R : ℕ}
    (hr : 0 < R) (keep : Fin n → Bool) (val : Fin n → A) (old : A)
    (H : ℕ) (k : Fin n) (hk : keep k = true) :
    eps A H ^ R ∣ algebraMap A (Jet A H) (val k) -
      jet H (point A k) (slide (modulus u j) R keep val old) := by
  have h := (slide_spec φ hv hr keep val old).2.2 k hk
  have d := _root_.map_dvd (jet H (point A k)) (dvd_neg.mpr h)
  rwa [neg_sub,map_sub,jet_C,map_pow,jet_movement] at d
end

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
  {K : ι → Type} [∀ i, CommRing (K i)]
  {v H R m : ι → ℕ} (r : Scalar B x K)

theorem recip_fast (hm : Fast B x (fun i => unary (m i)))
    (hv : Fast B x (fun i => unary (v i))) :
    At (B := B) (x := x) v (fun i j => r.rep i (recip (K i) (m i) j)) := by
  let I := Σ i, Fin (v i)
  let f : I → ι := Sigma.fst
  have u := Scalar.extendFin hv
  exact (r.pull f u.fst).invNat (u.fst.trans (hm.reindex f))
    (u.snd.add (.const u.1 (unary 1)))

theorem image_zero : Image r r (fun i => RingHom.id (K i))
    (fun i => evalRingHom (0 : K i)) := by
  refine ⟨fun _ a => eval_C, r.zero.congr (fun i => ?_), ?_⟩
  · simp
  · let f : (Σ i, K i) → ι := Sigma.fst
    exact (Fast.refl ((r.zero.1.reindex f).pair r.size)).snd

theorem image_jet (hH : Fast B x (fun i => unary (H i)))
    {a : ∀ i, K i} (ha : r.Has a) :
    Image r (r.jet hH) (fun _i => algebraMap _ _)
      (fun i => (jet (H i) (a i)).toRingHom) := by
  refine ⟨fun _ z => jet_C _ _ z, ?_, ?_⟩
  · exact ((r.jet hH).add (r.eps hH) (r.lift hH ha)).congr fun i => by simp [jet_X]
  · let I := Σ i, K i
    let f : I → ι := Sigma.fst
    let y := fun i : I => pair (x i.1) (r.rep i.1 i.2)
    have u : Fast (B ∘ f) y y := Fast.refl ((r.zero.1.reindex f).pair r.size)
    exact (r.pull f u.fst).jetLift (n := H ∘ f) (a := fun j => j.2)
      (u.fst.trans (hH.reindex f)) u.snd

theorem slide_fast (hm : Fast B x (fun i => unary (m i)))
    (hH : Fast B x (fun i => unary (H i))) (hR : Fast B x (fun i => unary (R i)))
    (hv : Fast B x (fun i => unary (v i)))
    {k : ∀ i, Fin (v i)} (hk : Fast B x (fun i => unary (k i).val))
    (keep : ∀ i, Fin (v i) → Bool) (val : ∀ i, Fin (v i) → K i)
    {old : ∀ i, K i}
    (hg : At (B := B) (x := x) v (fun i j => [keep i j]))
    (ha : At (B := B) (x := x) v (fun i j => r.rep i (val i j)))
    (ho : r.Has old) :
    (r.jet hH).Has (fun i => jet (H i) (point (K i) (k i))
      (slide (m i) (R i) (keep i) (val i) (old i))) := by
  let t := fun i => @point (K i) _ (v i)
  let d := fun i => @dinv (K i) _ (v i) (m i)
  let e := fun i => @recip (K i) _ (v i) (m i)
  let p := image_jet r hH (a := fun i => t i (k i))
    (r.natCast (hk.add (.const hk.1 (unary 1))))
  let q := r.jet hH
  have ht := point_fast r hv
  have hi := dinv_fast r hm hv
  have a := (image_zero r).prescribe_fast hR hv t keep d val ht hi hg ha
  have b := p.prescribe_fast hR hv t keep d val ht hi hg ha
  have c := reset_fast q hR hv e keep _ _ p.constant p.argument
    (p.table (a := e) hv (recip_fast r hm hv)) hg
  have z := q.add b (q.mul c (p.apply (r.sub ho a)))
  refine z.congr ?_
  intro i
  simp only [slide,move,map_add,map_mul,jet_C,map_sub,t,d,e]
  rfl

end
end Sudoku.Frontier.Offset.Hermite

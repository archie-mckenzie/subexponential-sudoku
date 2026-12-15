import Sudoku.Offset.OffsetKernelBase
import Sudoku.Offset.OffsetPow

/-! Arithmetic enumeration of finite vectors. The first coordinate is the
least significant digit. A vector is stored as a concatenation of frames. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section

theorem pair_inj {a b c d : Bits} (e : pair a b = pair c d) : a = c ∧ b = d := by
  constructor
  · rw [← fst_eval a b, e, fst_eval]
  · rw [← snd_eval a b, e, snd_eval]

private theorem vec_step {n : ℕ} (f : Fin (n+1) → Bits) :
    vec (n+1) f = pair (f 0) (vec n (fun j => f j.succ)) := by
  simp [vec,List.finRange_succ,List.flatMap_map,pair]

theorem vec_inj (n : ℕ) : Function.Injective (vec n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro f g e
    rw [vec_step,vec_step] at e
    obtain ⟨a,b⟩ := pair_inj e
    funext i
    exact Fin.cases a (congrFun (ih b)) i

theorem word_inj {u : ℕ} : Function.Injective (@word u) := by
  intro f g e
  funext i
  exact List.singleton_injective (congrFun (vec_inj _ e) i)

theorem key_inj {h S J : ℕ} : Function.Injective (@key h S J) := by
  intro f g e
  apply powers_injective
  ext i
  exact by simpa using congrArg List.length (congrFun (vec_inj _ e) i)

theorem slot_inj {u h S J : ℕ} : Function.Injective (@slot u h S J) := by
  intro f g e
  obtain ⟨a,b⟩ := pair_inj e
  exact Prod.ext (word_inj a) (key_inj b)

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits}
    {h m : ι → ℕ}

theorem arg {n : ι → ℕ} (hn : Fast B x (fun i => unary (n i))) :
    let y := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) y y := by
  let π := fun j : Σ i, Fin (n i) => j.1
  apply Fast.refl
  apply (hn.1.reindex π).pair
  simp only [unary_length]
  exact (hn.small.reindex π).mono (fun j => j.2.isLt.le)

theorem digits (hh : Fast B x (fun i => unary (h i)))
    (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i)
    (sh : Small B (fun i => (m i)^h i))
    (v : ∀ i, Fin (m i ^ h i))
    (hv : Fast B x (fun i => unary (v i).val)) :
    Fast (fun j : Σ i, Fin (h i) => B j.1)
      (fun j => pair (x j.1) (unary j.2.val))
      (fun j => unary ((finFunctionFinEquiv.symm (v j.1)) j.2).val) := by
  let π := fun j : Σ i, Fin (h i) => j.1
  have t := arg hh
  have a := t.fst.trans (hm.reindex π)
  have z := t.fst.trans (hv.reindex π)
  have p := a.powVar t.snd ((sh.reindex π).mono fun j =>
    Nat.pow_le_pow_right (hp _) j.2.isLt.le)
  exact (z.div p).mod a

def nums {n m : ℕ} (f : Fin n → Fin m) : Bits := vec n (fun j => unary (f j).val)

theorem nums_inj {n m : ℕ} : Function.Injective (@nums n m) := by
  intro a b e
  funext i
  apply Fin.ext
  simpa using congrArg List.length (congrFun (vec_inj _ e) i)

def digitsEnum (m h : ℕ) : Fin (Fintype.card (Fin h → Fin m)) ≃ (Fin h → Fin m) :=
  (finCongr (Fintype.card_congr finFunctionFinEquiv |>.trans (Fintype.card_fin _))).trans
    finFunctionFinEquiv.symm

def numDomain (hh : Fast B x (fun i => unary (h i)))
    (hm : Fast B x (fun i => unary (m i))) (hp : ∀ i, 0 < m i)
    (sh : Small B (fun i => (m i)^h i)) :
    Domain B x (fun i => Fin (h i) → Fin (m i)) where
  rep _ := nums
  inj _ := nums_inj
  enum i := digitsEnum (m i) (h i)
  card := (hm.powVar hh sh).congr (fun i => by simp)
  atIdx := by
    have hc : Fast B x (fun i => unary (Fintype.card (Fin (h i) → Fin (m i)))) :=
      (hm.powVar hh sh).congr (fun i => by simp)
    let I := Σ i, Fin (Fintype.card (Fin (h i) → Fin (m i)))
    let π := fun j : I => j.1
    have t := arg hc
    have a := t.fst.trans (hh.reindex π)
    have b := t.fst.trans (hm.reindex π)
    let v := fun j : I => Fin.cast (show Fintype.card (Fin (h j.1) → Fin (m j.1)) =
      m j.1 ^ h j.1 by simp) j.2
    exact Fast.vec _ a (digits a b (fun j => hp j.1) (sh.reindex π) v t.snd)

end
end Sudoku.Frontier.Offset.Kernel

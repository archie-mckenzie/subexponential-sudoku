import Sudoku.Offset.OffsetKernelSlotWord
import Sudoku.Offset.OffsetKernelIndexFilter

/-! Enumerate a shell by filtering the bounded powers in radix S+1.
The scan costs polynomial overhead in (S+1)^h. -/
namespace Sudoku.Frontier.Offset.Kernel
open SimplexTaperPacket SimplexTaperShellPoly
noncomputable section
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {h S J : ι → ℕ}

private theorem pulses {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).flatMap (fun i => unary (f i)) = unary (∑ i, f i) := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons,List.flatMap_map, Fin.sum_univ_succ]
    change unary (f 0) ++ ((List.finRange n).flatMap fun i => unary (f i.succ)) = _
    rw [ih (fun i => f i.succ)]
    simp [unary]

theorem vecSum (hh : Fast B x (fun i => unary (h i))) {f : ∀ i, Fin (h i) → ℕ}
    (hf : Fast B x (fun i => vec (h i) (fun j => unary (f i j)))) :
    Fast B x (fun i => unary (∑ j, f i j)) := by
  have t := arg hh
  let π := fun j : Σ i, Fin (h i) => j.1
  have z := t.fst.trans (hf.reindex π)
  exact (Fast.tabFin (fun i j => unary (f i j)) hh
    (z.get (j := fun j => j.2) t.snd)).congr fun i => pulses _

def admissible (h S J : ℕ) (v : Fin h → Fin (S+1)) :=
  decide ((∑ j, (v j).val) ≤ S) && decide (S - (∑ j, (v j).val) ≤ J)

def keyCoords {h S J : ℕ} (a : Key h S J) :
    {v : Fin h → Fin (S+1) // admissible h S J v = true} := by
  have total := power_total a
  have fit := shell_fit a
  refine ⟨fun i => ⟨powers a i,?_⟩,?_⟩
  · have e : powers a i ≤ ∑ j, powers a j :=
      Finset.single_le_sum (f := fun j => powers a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  · simp only [admissible, Bool.and_eq_true,decide_eq_true_eq]
    omega

def keyIso (h S J : ℕ) :
    {v : Fin h → Fin (S+1) // admissible h S J v = true} ≃ Key h S J := by
  refine (Equiv.ofBijective (@keyCoords h S J) ⟨?_,?_⟩).symm
  · intro a b e
    apply powers_injective
    ext i
    exact congrArg (fun z => (z.val i).val) e
  · rintro ⟨v,hv⟩
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at hv
    let d := Finsupp.equivFunOnFinite.symm (fun j => (v j).val)
    obtain ⟨a,ha⟩ := power_exists (h := h) (S := S) (J := J) d hv.1 hv.2
    refine ⟨a,Subtype.ext ?_⟩
    funext i
    exact Fin.ext (congrArg (fun p => p i) ha)

theorem keyIso_code {h S J : ℕ} (v : {v : Fin h → Fin (S+1) // admissible h S J v = true}) :
    key (keyIso h S J v) = nums v.val := by
  have e : keyCoords (keyIso h S J v) = v := (keyIso h S J).symm_apply_apply v
  exact congrArg (fun a => nums a.val) e

def keyEquiv (h S J : ℕ) : Fin (Fintype.card (Key h S J)) ≃ Key h S J :=
  Domain.transferEnum (filterEnum (digitsEnum (S+1) h) (admissible h S J)) (keyIso h S J)

def keys (hh : Fast B x (fun i => unary (h i))) (hS : Fast B x (fun i => unary (S i)))
    (hJ : Fast B x (fun i => unary (J i))) (sh : Small B (fun i => (S i+1)^h i)) :
    Domain B x (fun i => Key (h i) (S i) (J i)) := by
  let d := numDomain hh (hS.add (Fast.const hS.1 (unary 1))) (fun _ => Nat.succ_pos _) sh
  let p := fun i => admissible (h i) (S i) (J i)
  let I := Σ i, Fin (h i) → Fin (S i + 1)
  let π := fun j : I => j.1
  let z := fun j : I => pair (x j.1) (d.rep j.1 j.2)
  have t : Fast (B ∘ π) z z := Fast.refl ((hS.1.reindex π).pair d.size)
  have a := t.fst.trans (hh.reindex π)
  have b := t.fst.trans (hS.reindex π)
  have c := t.fst.trans (hJ.reindex π)
  have sum := vecSum a (f := fun j k => (j.2 k).val) t.snd
  have ok : Fast (B ∘ π) z (fun j => [p j.1 j.2]) := (sum.le b).and ((b.sub sum).le c)
  exact (d.filter p ok).transport (fun i => keyIso (h i) (S i) (J i))
    (fun _ => key) (fun _ a => keyIso_code a)

theorem atKey (hh : Fast B x (fun i => unary (h i))) (hS : Fast B x (fun i => unary (S i)))
    (hJ : Fast B x (fun i => unary (J i))) (sh : Small B (fun i => (S i+1)^h i))
    {v : ∀ i, Fin (Fintype.card (Key (h i) (S i) (J i)))}
    (hv : Fast B x (fun i => unary (v i).val)) :
    Fast B x (fun i => key (keyEquiv (h i) (S i) (J i) (v i))) :=
  ((Fast.refl hv.1).pair hv).trans ((keys hh hS hJ sh).atIdx.reindex fun i => ⟨i,v i⟩)

theorem rankKey (hh : Fast B x (fun i => unary (h i))) (hS : Fast B x (fun i => unary (S i)))
    (hJ : Fast B x (fun i => unary (J i))) (sh : Small B (fun i => (S i+1)^h i))
    {w : ∀ i, Key (h i) (S i) (J i)} (hw : Fast B x (fun i => key (w i))) :
    Fast B x (fun i => unary ((keyEquiv (h i) (S i) (J i)).symm (w i)).val) :=
  (keys hh hS hJ sh).index (z := w) hw

end
end Sudoku.Frontier.Offset.Kernel

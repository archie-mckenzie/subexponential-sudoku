import Sudoku.Offset.OffsetStoreRoute

/-! Evaluating route requests by rank from a stored call. -/
namespace Sudoku.Frontier.Offset.Runner
open SimplexCall
noncomputable section
attribute [local irreducible] Size.T Plan.code
set_option maxHeartbeats 150000
set_option Elab.async false
variable {ι : Type} {s v : ι → ℕ} {x : ι → Bits} {a : Jobs s v}

private theorem smallRank {κ : Type} {D : κ → ℕ} {A : κ → Type} [∀ i, Fintype (A i)]
    (h : Small D (fun i => Fintype.card (A i))) (e : ∀ i, Enum (A i)) (u : ∀ i, A i) :
    Small D (fun i => (pos (e i) (u i)).length) := by
  simp only [pos, unary_length]
  exact h.mono fun i => ((e i).symm (u i)).isLt.le

theorem Job.read_routing (f : Fast (fee a) x (fun i => (a i).routing)) :
    Fast (fun j : Σ i, (a i).p.W.X => fee a j.1)
      (fun j => pair (x j.1) (pos (a j.1).p.ex j.2))
      (fun j => Kernel.word ((a j.1).route.word j.2)) ∧
    Fast (fun j : Rows a => fee a j.1)
      (fun j => pair (x j.1) (pos (a j.1).ei j.2))
      (fun j => let z := (a j.1).route.col j.2
                pair (tags a j.1 z.1) (Kernel.slot z.2)) ∧
    Fast (fun j : ReadsAt a => fee a j.1)
      (fun j => pair (x j.1) (pair (pos (a j.1).ei j.2.2)
        (pos ((a j.1).p.eo ((a j.1).route.site j.2.2))
          (j.2.1 ((a j.1).route.site j.2.2)))))
      (fun j => let z := (a j.1).route.addr j.2.1 j.2.2
                pair (packets a j.1 z.1) (Kernel.slot z.2)) := by
  have b := Job.sizes a
  refine ⟨?_,?_,?_⟩
  · let Z := Σ i, (a i).p.W.X
    let π := fun j : Z => j.1
    have id := Fast.refl ((f.1.reindex π).pair
      (smallRank (b.cardX.reindex π) (fun j => (a j.1).p.ex) (fun j => j.2)))
    have z := id.fst.trans (f.fst.reindex π)
    apply (Fast.get (j := fun j : Z => (a j.1).p.ex.symm j.2)
      (f := fun j : Z => (a j.1).wordAt) z id.snd).congr
    intro j
    simp only [wordAt, Equiv.apply_symm_apply]
  · let π := fun j : Rows a => j.1
    have id := Fast.refl ((f.1.reindex π).pair
      (smallRank (b.cardI.reindex π) (fun j => (a j.1).ei) (fun j => j.2)))
    have z := id.fst.trans (f.snd.fst.reindex π)
    apply (Fast.get (j := fun j : Rows a => (a j.1).ei.symm j.2)
      (f := fun j : Rows a => (a j.1).columnAt) z id.snd).congr
    intro j
    simp only [columnAt, tags, Equiv.apply_symm_apply]
  · let π := fun j : ReadsAt a => j.1
    let τ := fun j : ReadsAt a => (a j.1).route.site j.2.2
    let ψ := fun j : ReadsAt a => (⟨j.1, τ j⟩ : Σ i, (a i).p.W.X)
    have id := Fast.refl ((f.1.reindex π).pair
      ((smallRank (b.cardI.reindex π) (fun j => (a j.1).ei) (fun j => j.2.2)).pair
        (smallRank (b.options.reindex ψ) (fun j => (a j.1).p.eo (τ j))
          (fun j => j.2.1 (τ j)))))
    have z := id.fst.trans (f.snd.snd.reindex π)
    let j₀ := fun j : ReadsAt a => (a j.1).ei.symm j.2.2
    have w := Fast.get (j := j₀) (f := fun j : ReadsAt a => (a j.1).optionsAt)
      z id.snd.fst
    let Y := fun j : ReadsAt a => (a j.1).rowSite (j₀ j)
    have hy : Y = τ := by
      funext j
      simp only [Y,τ,rowSite,j₀,Equiv.apply_symm_apply]
    have idx := id.snd.snd.congr
      (z := fun j => pos ((a j.1).p.eo (Y j)) (j.2.1 (Y j)))
      (fun j => by rw [hy])
    have got := Fast.get
      (j := fun j : ReadsAt a => ((a j.1).p.eo (Y j)).symm (j.2.1 (Y j)))
      (f := fun j : ReadsAt a => (a j.1).packetAt (j₀ j)) w idx
    apply got.congr
    intro j
    change (a j.1).packetAt (j₀ j) (((a j.1).p.eo ((a j.1).rowSite (j₀ j))).symm
      (j.2.1 ((a j.1).rowSite (j₀ j)))) = _
    simp only [get_packet,j₀, Equiv.apply_symm_apply,packets]

end
end Sudoku.Frontier.Offset.Runner

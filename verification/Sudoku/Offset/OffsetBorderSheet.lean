import Sudoku.Offset.OffsetVec

/-! A length and a sequence of framed words. The transition from one
family to the next visits only the rows already stored. -/

namespace Sudoku.Frontier.Offset.Border

def rows {A : Type} (e : A → Bits) (l : List A) : Bits :=
  l.flatMap (fun a => pair (e a) [])

def sheet {A : Type} (e : A → Bits) (l : List A) : Bits :=
  pair (unary l.length) (rows e l)

theorem list_reindex {A : Type} (l : List A) :
    (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem rows_eq {A : Type} (e : A → Bits) (l : List A) :
    rows e l = vec l.length (fun j => e (l.get j)) := by
  have h := congrArg (fun L => rows e L) (list_reindex l)
  simpa only [rows, vec, List.flatMap_map, Function.comp_def] using h.symm

theorem length_bind {A R : Type} (l : List A) (g : A → List R) :
    unary (l.flatMap g).length = l.flatMap fun a => unary (g a).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,← ih]
    simp [unary]

theorem rows_bind {A R : Type} (e : R → Bits) (l : List A) (g : A → List R) :
    rows e (l.flatMap g) = l.flatMap fun a => rows e (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [rows] at ih ⊢
    exact ih

variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {A R : ι → Type}

theorem sheet_small {e : ∀ i, A i → Bits} {l : ∀ i, List (A i)}
    (hl : Small B (fun i => (l i).length))
    (he : Small (fun j : Σ i, Fin (l i).length => B j.1)
      (fun j => (e j.1 ((l j.1).get j.2)).length)) :
    Small B (fun i => (sheet (e i) (l i)).length) := by
  simp only [sheet, rows_eq]
  exact Small.pair (by simp only [unary_length]; exact hl) (Small.vec _ hl he)

theorem sheet_get {e : ∀ i, A i → Bits} {l : ∀ i, List (A i)}
    (h : Fast B x (fun i => sheet (e i) (l i))) {j : ∀ i, Fin (l i).length}
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => e i ((l i).get (j i))) := by
  have hv : Fast B x (fun i => vec (l i).length (fun k => e i ((l i).get k))) :=
    h.snd.congr fun i => rows_eq _ _
  exact hv.get hj

theorem below {n : ι → ℕ} (h : Fast B x (fun i => unary (n i))) :
    let y := fun j : Σ i, Fin (n i) => pair (x j.1) (unary j.2.val)
    Fast (fun j => B j.1) y y := by
  apply Fast.refl
  apply Small.pair (h.1.reindex (fun j : Σ i, Fin (n i) => j.1))
  simp only [unary_length]
  exact (h.small.reindex (fun j : Σ i, Fin (n i) => j.1)).mono fun j => j.2.isLt.le

theorem expand {e : ∀ i, A i → Bits} {l : ∀ i, List (A i)}
    (h : Fast B x (fun i => sheet (e i) (l i)))
    (u : ∀ i, R i → Bits) (g : ∀ i, A i → List (R i))
    (hg : Fast (fun j : Σ i, Fin (l i).length => B j.1)
      (fun j => pair (x j.1) (e j.1 ((l j.1).get j.2)))
      (fun j => sheet (u j.1) (g j.1 ((l j.1).get j.2)))) :
    Fast B x (fun i => sheet (u i) ((l i).flatMap (g i))) := by
  have hn : Fast B x (fun i => unary (l i).length) := h.fst
  have z := below hn
  let π := fun j : Σ i, Fin (l i).length => j.1
  have t := (z.fst.pair (sheet_get (z.fst.trans (h.reindex π)) (j := fun j => j.2) z.snd)).trans hg
  have a := Fast.tabFin (fun i j => unary (g i ((l i).get j)).length) hn t.fst
  have b := Fast.tabFin (fun i j => rows (u i) (g i ((l i).get j))) hn t.snd
  apply (a.pair b).congr
  intro i
  rw [sheet,length_bind,rows_bind]
  congr 1
  · have r := congrArg (fun L => L.flatMap fun v => unary (g i v).length) (list_reindex (l i))
    simpa only [List.flatMap_map,Function.comp_def] using r
  · have r := congrArg (fun L => L.flatMap fun v => rows (u i) (g i v)) (list_reindex (l i))
    simpa only [List.flatMap_map,Function.comp_def] using r

end Sudoku.Frontier.Offset.Border

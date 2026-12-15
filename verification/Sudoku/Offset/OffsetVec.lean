import Sudoku.Offset.OffsetTab

/-! Store a vector as a list of framed binary words, with the length of
each word given in terminated unary. A lookup skips exactly the number of
frames preceding the requested entry and projects the first remaining one. -/
namespace Sudoku.Frontier.Offset

def vec (n : ℕ) (f : Fin n → Bits) : Bits :=
  (List.finRange n).flatMap fun j => pair (f j) []

variable {ι : Type} {B : ι → ℕ} {x y : ι → Bits} {n : ι → ℕ}

theorem Small.pair (hx : Small B (fun i => (x i).length))
    (hy : Small B (fun i => (y i).length)) :
    Small B (fun i => (Offset.pair (x i) (y i)).length) := by
  simp only [pair_length]
  exact ((hx.add (.const _ 1)).add hx).add hy

private theorem tab_bound {α : Type} (g : α → Bits) (M : ℕ) (h : ∀ j, (g j).length ≤ M)
    (l : List α) : (l.flatMap g).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h a)

theorem Small.vec (f : ∀ i, Fin (n i) → Bits) (hn : Small B n)
    (hf : Small (fun j : Σ i, Fin (n i) => B j.1) (fun j => (f j.1 j.2).length)) :
    Small B (fun i => (Offset.vec (n i) (f i)).length) := by
  have hs := hf.pair (y := fun _ => []) (.const _ 0)
  obtain ⟨d,hd⟩ := hs
  apply (hn.mul (((Small.base B).add (.const _ 2)).pow d)).mono
  intro i
  simpa only [Offset.vec, List.length_finRange] using tab_bound (fun j => Offset.pair (f i j) [])
    ((B i + 2)^d) (fun j => hd ⟨i,j⟩) (List.finRange (n i))

theorem Fast.vec (f : ∀ i, Fin (n i) → Bits) (hn : Fast B x (fun i => unary (n i)))
    (hf : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (unary j.2.val)) (fun j => f j.1 j.2)) :
    Fast B x (fun i => Offset.vec (n i) (f i)) :=
  tabFin (fun i j => Offset.pair (f i j) []) hn (hf.pair (const hf.1 []))

private def rest {m : ℕ} (f : Fin m → Bits) (k : ℕ) :=
  ((List.finRange m).drop k).flatMap fun j => pair (f j) []

private theorem rest_zero {m : ℕ} (f : Fin m → Bits) : rest f 0 = vec m f := by
  simp [rest, vec]

private theorem rest_step {m : ℕ} (f : Fin m → Bits) (k : Fin m) :
    rest f k.val = pair (f k) (rest f (k.val+1)) := by
  have h : k.val < (List.finRange m).length := by simp
  unfold rest
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons, List.getElem_finRange]
  change pair (f k) [] ++ _ = _
  simp [pair]

private theorem rest_le {m : ℕ} (f : Fin m → Bits) (k : ℕ) :
    (rest f k).length ≤ (vec m f).length := by
  have e := congrArg (fun l : List (Fin m) => l.flatMap fun j => pair (f j) [])
    (List.take_append_drop k (List.finRange m))
  rw [List.flatMap_append] at e
  unfold vec
  rw [← e, List.length_append]
  exact Nat.le_add_left _ _

theorem Fast.get {f : ∀ i, Fin (n i) → Bits} {j : ∀ i, Fin (n i)}
    (h : Fast B x (fun i => Offset.vec (n i) (f i)))
    (hj : Fast B x (fun i => unary (j i).val)) :
    Fast B x (fun i => f i (j i)) := by
  let s i k := rest (f i) k
  have init : Fast B x (fun i => s i 0) := h.congr fun i => (rest_zero _).symm
  suffices done : Fast B x (fun i => s i (j i).val) by
    exact (done.congr (fun i => rest_step (f i) (j i))).fst
  apply Fast.iter s hj init
  let I := Σ i, Fin (j i).val
  let b : I → ℕ := fun u => B u.1
  let w : I → Bits := fun u => Offset.pair (x u.1) (Offset.pair (unary u.2.val) (s u.1 u.2.val))
  have l : Small b (fun u => (unary u.2.val).length) := by
    simp only [unary_length]
    exact (hj.small.reindex (fun u : I => u.1)).mono fun u => u.2.isLt.le
  have r : Small b (fun u => (s u.1 u.2.val).length) :=
    (h.length.reindex (fun u : I => u.1)).mono fun _ => rest_le ..
  have idw : Fast b w w := Fast.refl ((h.1.reindex (fun u : I => u.1)).pair (l.pair r))
  let idx : ∀ u : I, Fin (n u.1) := fun u => ⟨u.2.val, u.2.isLt.trans (j u.1).isLt⟩
  exact (idw.snd.snd.congr (fun u => rest_step (f u.1) (idx u))).snd

end Sudoku.Frontier.Offset

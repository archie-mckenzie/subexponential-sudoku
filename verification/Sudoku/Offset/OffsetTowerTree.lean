import Sudoku.Offset.OffsetJetBase

/-! Nested vectors and their flat mixed-radix ordering. The intermediate
table stores one subtree for each choice of the first n digits. -/
namespace Sudoku.Frontier.Offset.Tower
open private tab_bound from Sudoku.Offset.OffsetVec

def overhead (hs : List ℕ) := (hs.map (fun h => 2*h+2)).prod

def tree : List ℕ → (ℕ → Bits) → ℕ → ℕ → Bits
  | [], f, q, _ => f q
  | h::hs, f, q, m => vec h (fun i => tree hs f (q + m*i.val) (m*h))

def width (hs : List ℕ) (n : ℕ) := (hs.take n).prod
def cell (hs : List ℕ) (f : ℕ → Bits) (n q : ℕ) :=
  tree (hs.drop n) f q (width hs n)
def layer (hs : List ℕ) (f : ℕ → Bits) (n : ℕ) :=
  vec (width hs n) (fun j => cell hs f n j.val)

theorem width_step (hs : List ℕ) (n : Fin hs.length) :
    width hs (n.val+1) = width hs n.val * hs.get n := by
  rw [width,width,List.take_succ_eq_append_getElem n.isLt,List.prod_append,List.prod_singleton]
  rfl

theorem child (hs : List ℕ) (f : ℕ → Bits) (n : Fin hs.length) (q : ℕ) :
    cell hs f n.val q =
    vec (hs.get n) (fun k => cell hs f (n.val+1) (q+width hs n.val*k.val)) := by
  unfold cell
  rw [List.drop_eq_getElem_cons n.isLt,tree,width_step]
  rfl

theorem layer_start (hs : List ℕ) (f : ℕ → Bits) :
    layer hs f 0 = pair (tree hs f 0 1) [] := by
  change vec 1 (fun j => tree hs f j.val 1) = _
  simp [vec,List.finRange_succ]

theorem layer_end (hs : List ℕ) (f : ℕ → Bits) :
    layer hs f hs.length = vec hs.prod (fun j => f j.val) := by
  simp [layer,width,cell,tree,List.take_length]
  exact congrArg (fun m => vec m (fun j => f j.val)) (congrArg List.prod (List.take_length (l:=hs)))

theorem overhead_pos (hs : List ℕ) : 0 < overhead hs := by
  induction hs with
  | nil => exact Nat.zero_lt_one
  | cons h hs ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem prod_le (hs : List ℕ) : hs.prod ≤ overhead hs := by
  induction hs with
  | nil => exact le_rfl
  | cons h hs ih =>
    change h*hs.prod ≤ (2*h+2)*overhead hs
    exact Nat.mul_le_mul (by omega) ih

theorem width_pos (hs : List ℕ) (p : ∀ h ∈ hs, 0 < h) (n : ℕ) :
    0 < width hs n := by
  change 0 < (hs.take n).prod
  exact List.prod_pos (fun k hk => p k (List.mem_of_mem_take hk))

theorem overhead_parts (hs : List ℕ) (n : ℕ) :
    overhead (hs.take n) ≤ overhead hs ∧ overhead (hs.drop n) ≤ overhead hs := by
  have h : overhead (hs.take n)*overhead (hs.drop n) = overhead hs := by
    simp only [overhead,← List.prod_append,← List.map_append,List.take_append_drop]
  exact ⟨(Nat.le_mul_of_pos_right _ (overhead_pos _)).trans_eq h,
    (Nat.le_mul_of_pos_left _ (overhead_pos _)).trans_eq h⟩

theorem tree_size (hs : List ℕ) (f : ℕ → Bits) (A : ℕ) (hf : ∀ n, (f n).length ≤ A)
    (q m : ℕ) :
    (tree hs f q m).length + 1 ≤ overhead hs * (A+1) := by
  induction hs generalizing q m with
  | nil => simpa [tree,overhead] using hf q
  | cons h hs ih =>
    let D := overhead hs*(A+1)
    have dp : 0 < D := Nat.mul_pos (overhead_pos _) (Nat.succ_pos _)
    let g (j : Fin h) := pair (tree hs f (q + m*j.val) (m*h)) []
    have t := tab_bound g (2*D) (fun j => by
      simp only [g,pair_length,List.length_nil]
      have e := ih (q + m*j.val) (m*h)
      change _ ≤ D at e
      omega) (List.finRange h)
    rw [List.length_finRange] at t
    change ((List.finRange h).flatMap g).length + 1 ≤ (2*h+2)*overhead hs*(A+1)
    rw [Nat.mul_assoc]
    change _ ≤ (2*h+2)*D
    exact (Nat.add_le_add_right t 1).trans (by nlinarith)

variable {ι : Type} {B : ι → ℕ} {hs : ι → List ℕ} {f : ι → ℕ → Bits}

theorem layer_small (sz : Small B (fun i => overhead (hs i)))
    (small : Small (fun j : ι × ℕ => B j.1) (fun j => (f j.1 j.2).length))
    (n : ι → ℕ) : Small B (fun i => (layer (hs i) (f i) (n i)).length) := by
  obtain ⟨d,hd⟩ := small
  apply Small.vec (fun i j => cell (hs i) (f i) (n i) j.val)
    (sz.mono (fun i => (prod_le _).trans (overhead_parts (hs i) (n i)).1))
  let I := Σ i, Fin (width (hs i) (n i))
  have v := (sz.mul ((Small.mkPow B d).add (.const B 1))).reindex (fun j : I => j.1)
  apply v.mono
  intro j
  have h := tree_size ((hs j.1).drop (n j.1)) (f j.1) ((B j.1+2)^d) (fun t => hd (j.1,t)) j.2.val
    (width (hs j.1) (n j.1))
  exact (Nat.le_succ _).trans (h.trans (Nat.mul_le_mul_right _ (overhead_parts _ _).2))

end Sudoku.Frontier.Offset.Tower

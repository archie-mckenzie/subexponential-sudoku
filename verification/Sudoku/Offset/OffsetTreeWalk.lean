import Sudoku.Offset.OffsetTreeSize

/-! A nonterminal instruction of the interpreter is a call of a single
fixed piece of code. Its next output includes the flag for the enclosing
loop. A traversal can be prefixed to any continuation trace. -/
namespace Sudoku.Frontier.Offset.Tree
variable {ι : Type} {t : Tree ι}

inductive Walk (p : Code) : Bits → Bits → ℕ → Prop where
  | refl (x : Bits) : Walk p x x 0
  | one {x y : Bits} {n : ℕ} : Run p x y n →
      Walk p (true :: x) y (n + 100*(x.length+y.length+2))
  | trans {x y z : Bits} {n m : ℕ} :
      Walk p x y n → Walk p y z m → Walk p x z (n+m)

theorem Walk.cont {p : Code} {x y z : Bits} {n m : ℕ}
    (w : Walk p x y n) (r : Run (.loop p) y z m) :
    Run (.loop p) x z (n+m) := by
  induction w generalizing m with
  | refl => simpa using r
  | one h =>
    rw [Nat.add_right_comm]
    exact h.more r
  | trans _ _ left right =>
    rw [Nat.add_assoc]
    exact left (right r)

def distance (p : Code) (x y : Bits) (k : ℕ) :=
  ∃ n, Walk p x y n ∧ n ≤ k

namespace distance
variable {p : Code} {x y z : Bits} {n m : ℕ}
theorem trans (h : distance p x y n) (g : distance p y z m) : distance p x z (n + m) := by
  obtain ⟨n',x',u⟩ := h
  obtain ⟨m',y',v⟩ := g
  exact ⟨_,x'.trans y', Nat.add_le_add u v⟩

theorem mono (h : distance p x y n) (e : n ≤ m) : distance p x y m := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨a,u,v.trans e⟩

theorem one {L T : ℕ} (hl : x.length ≤ L) (h : ∃ n, Run p x y n ∧ n ≤ T) :
    distance p (true :: x) y (T + 100*(L+T+2)) := by
  obtain ⟨n,r,e⟩ := h
  have hy := r.length
  exact ⟨_,.one r,by omega⟩
end distance

def stackFee (f : ℕ) := f + 1 + f

/-- Bounds for all calls sharing one input budget. -/
structure Limit (t : Tree ι) (p : Code) (b : ℕ) where
  f : ℕ
  v : ℕ
  cap : ℕ
  d : ℕ
  frame_ok : ∀ i, t.budget i = b → ∀ k, k ≤ t.arity i → (t.frame i k).length ≤ f
  val_ok : ∀ i, t.budget i = b → (t.val i).length ≤ v
  code : t.Moves p d

namespace Limit
variable {p : Code} {b : ℕ} (r : Limit t p b)

def width := 2 + stackFee r.f + r.cap + 2 * r.v + 1

def tick := (b + r.cap + 2)^r.d

def allowance := r.tick + 100*(r.width + r.tick + 2)

def Fits (i : ι) (s : List Bits) :=
  (stackBits s).length + t.work i * stackFee r.f ≤ r.cap

theorem space {i : ι} {s : List Bits} (h : r.Fits i s) : (stackBits s).length ≤ r.cap :=
  (Nat.le_add_right ..).trans h

theorem enter_le {i : ι} {s : List Bits} (e : t.budget i = b) (hs : r.Fits i s)
    {k : ℕ} (hk : k ≤ t.arity i) :
    (t.enter i k s).tail.length ≤ r.width := by
  have x := r.frame_ok i e k hk
  have y := r.space hs
  simp only [enter,List.tail_cons,List.length_cons,pair_length,width,stackFee]
  omega

theorem tick_le {i : ι} {s : List Bits} (e : t.budget i = b) (hs : r.Fits i s) :
    (t.budget i + (stackBits s).length + 2)^r.d ≤ r.tick :=
  Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add e.le (r.space hs)) 2) _

theorem begin_call {i : ι} {s : List Bits} (e : t.budget i = b)
    (hs : r.Fits i s) (j : Fin (t.arity i)) :
    distance p (t.enter i j.val s)
      (t.enter (t.child i j) 0 (t.frame i j.val :: s)) r.allowance := by
  obtain ⟨n,h,g⟩ := r.code.1 i j s
  exact distance.one (r.enter_le e hs j.isLt.le) ⟨n,h,g.trans (r.tick_le e hs)⟩

theorem end_call {i : ι} {s : List Bits} (e : t.budget i = b)
    (hs : r.Fits i s) (j : Fin (t.arity i)) :
    distance p (resume (t.val (t.child i j)) (t.frame i j.val :: s))
      (t.enter i (j.val+1) s) r.allowance := by
  obtain ⟨n,h,g⟩ := r.code.2.2 i j s
  have hl : (resume (t.val (t.child i j)) (t.frame i j.val :: s)).tail.length ≤ r.width := by
    have x := r.frame_ok i e j.val j.isLt.le
    have y := r.space hs
    have z := r.val_ok (t.child i j) ((t.same i j).trans e)
    simp only [resume,List.tail_cons,List.length_cons,pair_length,width,stackFee]
    unfold stackBits at y
    omega
  exact distance.one hl ⟨n,h,g.trans (r.tick_le e hs)⟩

theorem finish {i : ι} {s : List Bits} (e : t.budget i = b)
    (hs : r.Fits i s) :
    distance p (t.enter i (t.arity i) s) (resume (t.val i) s) r.allowance := by
  obtain ⟨n,h,g⟩ := r.code.2.1 i s
  exact distance.one (r.enter_le e hs le_rfl) ⟨n,h,g.trans (r.tick_le e hs)⟩

theorem decrease (t : Tree ι) (i : ι) (j : Fin (t.arity i)) :
    t.work (t.child i j) + 1 ≤ t.work i := by
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left
    (Finset.single_le_sum (f := fun a => t.work (t.child i a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) _).trans (t.bound i)

theorem fits_child {i : ι} {s : List Bits} (e : t.budget i = b)
    (hs : r.Fits i s) (j : Fin (t.arity i)) :
    r.Fits (t.child i j) (t.frame i j.val :: s) := by
  have g := Nat.mul_le_mul_right (stackFee r.f) (decrease t i j)
  rw [Nat.succ_mul] at g
  have x := r.frame_ok i e j.val j.isLt.le
  unfold Fits at hs ⊢
  rw [stack_cons,pair_length]
  unfold stackFee at *
  omega

end Limit
end Sudoku.Frontier.Offset.Tree

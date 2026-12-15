import Sudoku.Offset.OffsetNat

/-! Compile an indexed fold when its states fit a uniform polynomial bound.
The state index here is logical. It is not an input to the machine. -/
namespace Sudoku.Frontier.Offset
variable {ι : Type} {B : ι → ℕ} {x : ι → Bits} {n : ι → ℕ}

theorem Small.mkPow (C : ι → ℕ) (d : ℕ) : Small C (fun i => (C i + 2)^d) := ⟨d, fun _ => le_rfl⟩

private theorem travel {p : Code} {z : Bits} {T : ℕ}
    (a : ℕ → Bits) (k : ℕ) (h : a k = false :: z)
    (hz : z.length ≤ T) (f : ∀ j < k, ∃ u t, a j = true :: u ∧
      Run p u (a (j+1)) t ∧ t ≤ T ∧ u.length ≤ T) :
    ∃ t, Run (.loop p) (a 0) z t ∧ t ≤ (k+1)*(500*(T+2)) := by
  induction k generalizing a with
  | zero =>
    rw [h]
    exact ⟨_,.done p,by omega⟩
  | succ k ih =>
    obtain ⟨u,t,e,r,g,l⟩ := f 0 (by omega)
    obtain ⟨m,hr,hm⟩ := ih (fun i => a (i+1)) h
      (fun j hj => f (j+1) (by omega))
    rw [e]
    refine ⟨_,r.more hr,?_⟩
    have hi := r.length
    simp only [Nat.zero_add] at hi hr ⊢
    rw [Nat.succ_mul (k+1) (500*(T+2))]
    omega

theorem Fast.loop (a : ι → ℕ → Bits) (z : ι → Bits)
    (hn : Small B n) (init : Fast B x (fun i => a i 0))
    (stop : ∀ i, a i (n i) = false :: z i)
    (active : ∀ i j, j < n i → (a i j).head? = some true)
    (step : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => (a j.1 j.2.val).tail) (fun j => a j.1 (j.2.val+1))) :
    Fast B x z := by
  obtain ⟨⟨d,hd⟩,p,t,⟨e,he⟩,hr⟩ := step
  obtain ⟨c,hc⟩ := init.length
  let T := fun i => (B i + 2)^c + (B i + 2)^d + (B i + 2)^e
  have st : Small B T := ((Small.mkPow B c).add (Small.mkPow B d)).add (Small.mkPow B e)
  have h (i : ι) : ∃ t, Run (.loop p) (a i 0) (z i) t ∧ t ≤ (n i+1)*(500*(T i+2)) := by
    apply travel (a i) (n i) (stop i)
    · have h : (a i (n i)).length ≤ T i := by
        cases en : n i with
        | zero => exact (hc i).trans (by unfold T; omega)
        | succ k =>
          have hj : k < n i := by omega
          have hh : (a i (k+1)).length ≤ (B i+2)^e :=
            (hr ⟨i,k,hj⟩).length.trans (he _)
          exact hh.trans (Nat.le_add_left ..)
      rw [stop,List.length_cons] at h
      omega
    · intro j hj
      let q : Σ i, Fin (n i) := ⟨i,j,hj⟩
      refine ⟨(a i j).tail,t q,?_,hr q,(he q).trans (Nat.le_add_left ..),
        (hd q).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))⟩
      have hh := active i j hj
      cases hh' : a i j <;> simp_all only [List.head?_nil, List.head?_cons,
        reduceCtorEq, Option.some.injEq,List.tail_cons]
  choose t r ht using h
  exact init.trans ⟨init.length,.loop p,t,((hn.add (.const B 1)).mul
    ((Small.const B 500).mul (st.add (.const B 2)))).mono ht,r⟩

private def tape (a : Bits) (s : ℕ → Bits) (n i : ℕ) :=
  pair (unary (n-i)) (pair a (pair (unary i) (s i)))

theorem Fast.iter (s : ι → ℕ → Bits)
    (hn : Fast B x (fun i => unary (n i)))
    (h0 : Fast B x (fun i => s i 0))
    (hs : Fast (fun j : Σ i, Fin (n i) => B j.1)
      (fun j => Offset.pair (x j.1) (Offset.pair (unary j.2.val) (s j.1 j.2.val)))
      (fun j => s j.1 (j.2.val+1))) :
    Fast B x (fun i => s i (n i)) := by
  let a := fun i j => tape (x i) (s i) (n i) j
  have active (i : ι) (j : ℕ) (hj : j < n i) : (a i j).head? = some true := by
    simp only [a,tape,Offset.pair,unary_length]
    rw [show n i - j = n i - j - 1 + 1 by omega,List.replicate_succ]
    rfl
  have start : Fast B x (fun i => a i 0) :=
    hn.pair ((Fast.refl hn.1).pair ((Fast.const hn.1 (unary 0)).pair h0))
  let vals := fun i => Offset.pair (x i) (Offset.pair (unary (n i)) (s i (n i)))
  suffices out : Fast B x vals from out.snd.snd
  apply Fast.loop a vals hn.small start (by intro i; simp [a,tape,vals,Offset.pair,unary]) active
  let J := Σ i, Fin (n i)
  let y := fun j : J => (a j.1 j.2.val).tail
  let D := fun j : J => B j.1
  have sz : Small D (fun j => (y j).length) := by
    have sn : Small D (fun j => n j.1) := hn.small.reindex Sigma.fst
    refine (((sn.add (.const D 1)).add sn).add hs.1).mono ?_
    intro j
    simp only [y,a,tape,List.length_tail, pair_length,unary_length]
    omega
  have cur : Fast D y (fun j => a j.1 j.2.val) := by
    apply ((Fast.const sz [true]).cat (Fast.refl sz)).congr
    intro j
    have e := active j.1 j.2.val j.2.isLt
    unfold y
    cases w : a j.1 j.2.val <;> simp [w] at e ⊢
    exact e
  have rem := cur.fst.sub (Fast.const sz (unary 1))
  have idx := cur.snd.snd.fst.add (Fast.const sz (unary 1))
  exact (rem.pair (cur.snd.fst.pair (idx.pair (cur.snd.trans hs)))).congr
    (fun j => by simp only [a,tape,Nat.sub_sub])
end Sudoku.Frontier.Offset

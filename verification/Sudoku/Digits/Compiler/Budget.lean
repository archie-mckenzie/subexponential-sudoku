import Sudoku.Digits.Compiler.Language

/-! Size and time envelopes for bounded word expressions. The extra argument
of a tabulated body is a unary index into the bound word. A let-bound body's
extra argument is the value of its first subexpression. -/
namespace Sudoku.Frontier.DigitWireLang

def wrap (x : ℕ) : ℕ := 1000 * (x+2)^4

def Expr.budget {n : ℕ} : Expr n → ℕ → ℕ
  | .arg _, B => wrap B
  | .lit w, _ => wrap w.length
  | .cat a b, B | .atBit a b, B => wrap (a.budget B + b.budget B)
  | .size a, B | .drop a, B => wrap (a.budget B)
  | .ifHead c a b, B => wrap (c.budget B + a.budget B + b.budget B)
  | .tab a f, B | .letE a f, B => wrap (a.budget B + f.budget (B + a.budget B))

theorem wrap_large (x : ℕ) : (x+2)^2 * 20 ≤ wrap x := by
  have h := Nat.pow_le_pow_right (show 0 < x+2 by omega) (by decide : 2 ≤ 4)
  unfold wrap
  omega

theorem le_wrap (x : ℕ) : x ≤ wrap x := by
  have h := wrap_large x
  nlinarith only [h, Nat.zero_le (x^2)]

theorem one_le_wrap (x : ℕ) : 1 ≤ wrap x := by
  have h := wrap_large x
  nlinarith only [h, Nat.zero_le (x^2), Nat.zero_le x]

private theorem length_flatMap_le {α β : Type*} (f : α → List β) (xs : List α)
    (K : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hhead := h x List.mem_cons_self
    omega

private theorem cons_bounded {n B : ℕ} {v : Fin n → Word} {w : Word} {K : ℕ}
    (hv : ∀ i, (v i).length ≤ B) (hw : w.length ≤ K) :
    ∀ i, (Fin.cons (α := fun _ : Fin (n+1) => Word) w v i).length ≤ B + K := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hw.trans (Nat.le_add_left _ _)
  · simpa using (hv j).trans (Nat.le_add_right _ _)

theorem Expr.length_le_budget {n : ℕ} (e : Expr n) (v : Fin n → Word) (B : ℕ)
    (hv : ∀ i, (v i).length ≤ B) : (e.eval v).length ≤ e.budget B := by
  induction e generalizing B with
  | arg i => simpa only [Expr.eval, Expr.budget] using (hv i).trans (le_wrap B)
  | lit w => simpa only [Expr.eval, Expr.budget] using le_wrap w.length
  | cat a b ia ib =>
    simpa [Expr.eval, Expr.budget] using
      (Nat.add_le_add (ia v B hv) (ib v B hv)).trans (le_wrap _)
  | size a ia => simpa [Expr.eval, Expr.budget] using (ia v B hv).trans (le_wrap _)
  | drop a ia =>
    simp only [Expr.eval, Expr.budget, List.length_tail]
    exact (Nat.sub_le ..).trans ((ia v B hv).trans (le_wrap _))
  | ifHead c a b _ ia ib =>
    simp only [Expr.eval, Expr.budget]
    split
    · exact (ia v B hv).trans ((by omega : a.budget B ≤ c.budget B + a.budget B + b.budget B).trans (le_wrap _))
    · exact (ib v B hv).trans ((Nat.le_add_left _ _).trans (le_wrap _))
  | atBit a b _ _ => simpa only [Expr.eval, Expr.budget, List.length_cons, List.length_nil] using one_le_wrap (a.budget B + b.budget B)
  | letE a f ia iF =>
    simp only [Expr.eval, Expr.budget]
    have hf := iF (Fin.cons (a.eval v) v) (B+a.budget B) (cons_bounded hv (ia v B hv))
    exact hf.trans ((Nat.le_add_left _ _).trans (le_wrap _))
  | tab a f ia iF =>
    have ha := ia v B hv
    let K := f.budget (B + a.budget B)
    have hbody (i : ℕ) (hi : i ∈ List.range (a.eval v).length) :
        (f.eval (Fin.cons (List.replicate i true) v)).length ≤ K :=
      iF (Fin.cons (List.replicate i true) v) (B + a.budget B)
        (cons_bounded hv (by simpa only [List.length_replicate] using (List.mem_range.mp hi).le.trans ha))
    have h := length_flatMap_le (fun i => f.eval (Fin.cons (List.replicate i true) v))
      (List.range (a.eval v).length) K hbody
    simp only [List.length_range] at h
    have hprod := Nat.mul_le_mul_right K ha
    have hp := wrap_large (a.budget B + K)
    simp only [Expr.eval, Expr.budget]
    change _ ≤ wrap (a.budget B + K)
    refine h.trans (hprod.trans ?_)
    nlinarith only [hp, Nat.zero_le ((a.budget B)^2), Nat.zero_le (K^2),
      Nat.zero_le (a.budget B * K), Nat.zero_le (a.budget B), Nat.zero_le K]

private def Bounded (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ B, f B ≤ C * (B+1)^d

private theorem bounded_const (c : ℕ) : Bounded (fun _ => c) := ⟨c,0,by simp⟩
private theorem bounded_id : Bounded id := ⟨1,1,by simp⟩

private theorem bounded_add {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun B => f B + g B) := by
  obtain ⟨C,d,hd⟩ := hf
  obtain ⟨A,e,he⟩ := hg
  refine ⟨C+A,max d e, fun B => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hd B).trans <| Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
    ((he B).trans <| Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

private theorem bounded_comp {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun B => f (g B)) := by
  obtain ⟨Cf,df,hf⟩ := hf
  obtain ⟨C,d,h⟩ := bounded_add hg (bounded_const 1)
  refine ⟨Cf*C^df,d*df, fun B => ?_⟩
  have hp := Nat.pow_le_pow_left (h B) df
  calc
    f (g B) ≤ Cf * (g B + 1)^df := hf _
    _ ≤ Cf * (C*(B+1)^d)^df := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private theorem bounded_wrap : Bounded wrap := by
  refine ⟨1000 * 2^4,4,fun B => ?_⟩
  have he : B+2 ≤ 2*(B+1) := by omega
  calc wrap B ≤ 1000*(2*(B+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
       _ = _ := by ring

theorem Expr.budget_poly {n : ℕ} (e : Expr n) :
    ∃ C d : ℕ, ∀ B, e.budget B ≤ C * (B+1)^d := by
  change Bounded (fun B => e.budget B)
  induction e with
  | arg => simpa only [Expr.budget] using bounded_wrap
  | lit w => simpa only [Expr.budget] using bounded_const (wrap w.length)
  | cat _ _ ha hb | atBit _ _ ha hb =>
    simpa only [Expr.budget] using bounded_comp bounded_wrap (bounded_add ha hb)
  | size _ ha | drop _ ha => simpa only [Expr.budget] using bounded_comp bounded_wrap ha
  | ifHead _ _ _ hc ha hb =>
    simpa only [Expr.budget] using bounded_comp bounded_wrap (bounded_add (bounded_add hc ha) hb)
  | tab _ _ ha hf | letE _ _ ha hf =>
    simpa only [Expr.budget, id_eq] using
      bounded_comp bounded_wrap (bounded_add ha (bounded_comp hf (bounded_add bounded_id ha)))

end Sudoku.Frontier.DigitWireLang

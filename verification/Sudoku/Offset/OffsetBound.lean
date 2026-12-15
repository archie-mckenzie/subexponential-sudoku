import Sudoku.Offset.OffsetCode

/-! Polynomial overhead is uniform across all indices. Neither the code nor
the polynomial's degree can depend on an index, including the board size. -/
namespace Sudoku.Frontier.Offset
open DigitWireLang
variable {ι κ : Type} {B x y : ι → ℕ}

def Small (B f : ι → ℕ) : Prop := ∃ d : ℕ, ∀ i, f i ≤ (B i + 2)^d

theorem Small.mono (h : Small B x) (e : ∀ i, y i ≤ x i) : Small B y := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun i => (e i).trans (h i)⟩

theorem Small.reindex (h : Small B x) (f : κ → ι) : Small (B ∘ f) (x ∘ f) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun i => h (f i)⟩

theorem Small.base (B : ι → ℕ) : Small B B := ⟨1,fun i => by simp⟩
theorem Small.const (B : ι → ℕ) (k : ℕ) : Small B (fun _ => k) :=
  ⟨k,fun _i => (Nat.lt_two_pow_self (n := k)).le.trans
    (Nat.pow_le_pow_left (Nat.le_add_left _ _) k)⟩

theorem Small.add (h : Small B x) (g : Small B y) : Small B (fun i => x i + y i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  refine ⟨max a b + 1,fun i => ?_⟩
  have p : 0 < B i + 2 := by omega
  have u := (h i).trans (Nat.pow_le_pow_right p (le_max_left a b))
  have v := (g i).trans (Nat.pow_le_pow_right p (le_max_right a b))
  rw [pow_succ,Nat.mul_add, Nat.mul_two]
  exact (Nat.add_le_add u v).trans (Nat.le_add_left _ _)

theorem Small.mul (h : Small B x) (g : Small B y) : Small B (fun i => x i * y i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨a+b,fun i => (Nat.mul_le_mul (h i) (g i)).trans_eq (pow_add ..).symm⟩

theorem Small.pow (h : Small B x) (k : ℕ) : Small B (fun i => x i ^ k) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d*k,fun i => (Nat.pow_le_pow_left (h i) k).trans_eq (pow_mul ..).symm⟩

theorem Small.trans (h : Small B x) (g : Small x y) : Small B y := by
  obtain ⟨d,g⟩ := g
  exact ((h.add (.const B 2)).pow d).mono g

theorem Run.length {p : Code} {a b : Bits} {n : ℕ} (h : Run p a b n) :
    b.length ≤ n := by
  induction h with
  | atom e x =>
    exact (e.length_le_budget _ x.length (fun _ => le_rfl))
  | comp => omega
  | cat _ _ h g => simp only [List.length_append]; omega
  | test => omega
  | done => omega
  | more => omega

def Fast (B : ι → ℕ) (a b : ι → Bits) : Prop :=
  Small B (fun i => (a i).length) ∧
  ∃ (p : Code) (n : ι → ℕ), Small B n ∧ ∀ i, Run p (a i) (b i) (n i)
end Sudoku.Frontier.Offset

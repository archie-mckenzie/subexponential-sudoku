import OAI.Algorithms.SubexponentialSAT.SAT
import Sudoku.SequentialOneCNF

/-!
# Linear-size CNF encoding of sparse exact covers

Each incidence row receives its own sequential exactly-one counter. Original
set variables are shared between rows; prefix variables are private to a row.
-/

namespace Sudoku.SparseCoverCNF

open OAI.Algorithms.SubexponentialSAT
open scoped BigOperators

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def renameLiteral (f : V → W) (l : SAT.Literal V) : SAT.Literal W :=
  ⟨f l.variable, l.positive⟩

def renameClause (f : V → W) (C : SAT.Clause V) : SAT.Clause W :=
  C.image (renameLiteral f)

def rename (f : V → W) (F : SAT.CNF V) : SAT.CNF W :=
  F.image (renameClause f)

@[simp] theorem eval_renameClause (f : V → W) (C : SAT.Clause V) (a : W → Bool) :
    (renameClause f C).eval a = C.eval (a ∘ f) := by
  apply Bool.eq_iff_iff.mpr
  simp [renameClause, SAT.Clause.eval_eq_true, renameLiteral]

@[simp] theorem eval_rename (f : V → W) (F : SAT.CNF V) (a : W → Bool) :
    (rename f F).eval a = F.eval (a ∘ f) := by
  apply Bool.eq_iff_iff.mpr
  simp [rename, renameClause, renameLiteral, SAT.CNF.eval_eq_true]

theorem card_rename_le (f : V → W) (F : SAT.CNF V) :
    (rename f F).card ≤ F.card := Finset.card_image_le

theorem width_rename (f : V → W) (F : SAT.CNF V) {k : ℕ}
    (h : SAT.WidthAtMost k F) : SAT.WidthAtMost k (rename f F) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
  exact Finset.card_image_le.trans (h D hD)

theorem satisfiable_rename_equiv (e : V ≃ W) (F : SAT.CNF V) :
    SAT.Satisfiable (rename e F) ↔ SAT.Satisfiable F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ e, (eval_rename _ _ _).symm.trans ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ e.symm, ?_⟩
    simpa [Function.comp_def] using ha

section Rows

variable {U E : Type*} [Fintype U] [DecidableEq U] [DecidableEq E]

/-- Original set variables and a private prefix counter for each requirement. -/
abbrev Var (rows : U → List E) := E ⊕ (Σ u : U, Fin ((rows u).length + 1))

def localFormula (rows : U → List E) (u : U) : SAT.CNF (Var rows) :=
  SequentialOneCNF.formula
    (fun i : Fin (rows u).length => Sum.inl ((rows u).get i))
    (fun i : Fin ((rows u).length + 1) => Sum.inr ⟨u, i⟩)

/-- The formula includes every requirement, even an empty incidence row. -/
def encode (rows : U → List E) : SAT.CNF (Var rows) :=
  Finset.univ.biUnion (localFormula rows)

theorem eval_encode_iff (rows : U → List E) (a : Var rows → Bool) :
    (encode rows).eval a = true ↔ ∀ u, (localFormula rows u).eval a = true := by
  simp only [SAT.CNF.eval_eq_true, encode, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · intro h u C hC
    exact h C ⟨u, hC⟩
  · rintro h C ⟨u, hC⟩
    exact h u C hC

/-- Satisfiability is exactly the existence of a shared set selection that
hits every incidence row once. Prefix counters are constructed independently. -/
theorem satisfiable_iff_sum (rows : U → List E) :
    SAT.Satisfiable (encode rows) ↔
      ∃ x : E → Bool, ∀ u, ∑ i : Fin (rows u).length,
        (x ((rows u).get i)).toNat = 1 := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun e => a (Sum.inl e), fun u => ?_⟩
    apply (SequentialOneCNF.exists_prefix_iff _).mp
    refine ⟨fun i => a (Sum.inr ⟨u, i⟩), ?_⟩
    exact (SequentialOneCNF.formula_eval_iff _ _ _).mp
      ((eval_encode_iff rows a).mp ha u)
  · rintro ⟨x, hx⟩
    have hp : ∀ u, ∃ p, SequentialOneCNF.ValidPrefix
        (fun i : Fin (rows u).length => x ((rows u).get i)) p :=
      fun u => (SequentialOneCNF.exists_prefix_iff _).mpr (hx u)
    choose p hp using hp
    refine ⟨Sum.elim x (fun z => p z.1 z.2), ?_⟩
    apply (eval_encode_iff _ _).mpr
    intro u
    exact (SequentialOneCNF.formula_eval_iff _ _ _).mpr (hp u)

theorem satisfiable_iff (rows : U → List E) :
    SAT.Satisfiable (encode rows) ↔
      ∃ x : E → Bool, ∀ u, ∃! i : Fin (rows u).length,
        x ((rows u).get i) = true := by
  rw [satisfiable_iff_sum]
  simp_rw [SequentialOneCNF.count_one_iff_unique]

/-- Total auxiliary variables are one per incidence and one per requirement. -/
theorem card_var [Fintype E] (rows : U → List E) :
    Fintype.card (Var rows) = Fintype.card E + ∑ u, ((rows u).length + 1) := by
  simp [Var]

theorem card_var_expanded [Fintype E] (rows : U → List E) :
    Fintype.card (Var rows) =
      Fintype.card E + Fintype.card U + ∑ u, (rows u).length := by
  rw [card_var]
  simp [Finset.sum_add_distrib]
  omega

/-- Four transition clauses per incidence, two endpoint clauses per row. -/
theorem card_encode_le (rows : U → List E) :
    (encode rows).card ≤ ∑ u, (4 * (rows u).length + 2) := by
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun u _ => SequentialOneCNF.card_formula_le _ _)

theorem card_encode_le_expanded (rows : U → List E) :
    (encode rows).card ≤ 4 * (∑ u, (rows u).length) + 2 * Fintype.card U := by
  convert card_encode_le rows using 1
  simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

theorem width_encode (rows : U → List E) : SAT.WidthAtMost 3 (encode rows) := by
  intro C hC
  obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hC
  exact SequentialOneCNF.width_formula _ _ C hu

/-- Relabel the finite variables for the upstream SAT machine interface.
This is a finite equivalence, not a primitive-machine preprocessing trace. -/
noncomputable def encodeFin [Fintype E] (rows : U → List E) :
    SAT.CNF (Fin (Fintype.card (Var rows))) :=
  rename (Fintype.equivFin (Var rows)) (encode rows)

theorem satisfiable_encodeFin_iff [Fintype E] (rows : U → List E) :
    SAT.Satisfiable (encodeFin rows) ↔ SAT.Satisfiable (encode rows) :=
  satisfiable_rename_equiv _ _

theorem width_encodeFin [Fintype E] (rows : U → List E) :
    SAT.WidthAtMost 3 (encodeFin rows) := width_rename _ _ (width_encode rows)

theorem card_encodeFin_le [Fintype E] (rows : U → List E) :
    (encodeFin rows).card ≤ 4 * (∑ u, (rows u).length) + 2 * Fintype.card U :=
  (card_rename_le _ _).trans (card_encode_le_expanded rows)

end Rows

end Sudoku.SparseCoverCNF

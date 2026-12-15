import Sudoku.Offset.SimplexCallRootBase
import Sudoku.Offset.SimplexOffsetPrepared
import Sudoku.Offset.SimplexTaperPacketNative

/-! The first recursive join is the actual marked Sudoku count on a
sparse leaf. Columns are permuted into the receiving site order and the
two local markers are multiplied once per site. -/

namespace Sudoku.Frontier.SimplexCallRoot
open Finset SimplexCall SimplexTaperPacket SimplexBandCatalog SimplexOffsetPacking
open SimplexTaperShellPoly (Key)
open SimplexTaperPacketNative (Coeff column input data marker rawMatrix)
open SimplexTaperRecovery (padded)
open scoped Classical
noncomputable section

variable {b u h S J k B H : ℕ} {P : Type} [Fintype P]
    {board : Board b} {R U E M : Finset (Candidate b)}

variable {d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u k B H}

def alignment (prep : d.Prepared E) :
    {e : Equiv.Perm (Cell b ⊕ P) // Function.Bijective (column d ∘ e) ∧
      ∀ i, (column d (e i)).2.1 = d.owner i} := by
  let layout : (Cell b ⊕ P) ≃ Word u × ((Fin k × Fin B) × Key h S J) :=
    (Equiv.ofBijective d.f ⟨d.f.injective,prep.full⟩).trans
      { toFun := fun x => (x.1.1.1,(x.1.2,x.2),x.1.1.2)
        invFun := fun y => (((y.1,y.2.2),y.2.1.1),y.2.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨e,he⟩ := match_columns layout d.owner _ prep.balanced
  refine ⟨e, Function.Bijective.comp ?_ e.bijective, he⟩
  refine ⟨SimplexTaperPacketNative.column_injective d, ?_⟩
  rintro ⟨q,x,a⟩
  obtain ⟨i,hi⟩ := layout.surjective (x,q,a)
  exact ⟨i,congrArg (fun y : Word u × ((Fin k × Fin B) × Key h S J) => (y.2.1,y.1,y.2.2)) hi⟩

def demand (a : (Catalog board R U E M u)) : (Cell b ⊕ P) → (Cell b ⊕ P) := padded P (grid a)

theorem permitted (prep : d.Prepared E) (a : (Catalog board R U E M u)) : d.supported (demand a) :=
  prep.routed _ ((legal a).2.2.1.trans inter_subset_left)

theorem request_local (prep : d.Prepared E) (a b' : (Catalog board R U E M u)) (i : (Cell b ⊕ P))
    (h : a (d.owner i) = b' (d.owner i)) :
    demand a i = demand b' i ∧
    d.pick _ (permitted prep a) i = d.pick _ (permitted prep b') i := by
  have same : demand a i = demand b' i := by
    cases i with
    | inl c =>
      rw [prep.labels] at h
      exact congrArg Sum.inl (Prod.ext rfl (local_value a b' c h))
    | inr _ => rfl
  have same_request (j j' : Cell b ⊕ P) (h : j = j')
      (h₁ : d.owner i ∈ d.owners j) (h₂ : d.owner i ∈ d.owners j') :
      (⟨j,d.owner i,h₁⟩ : Request d.owners) = ⟨j',d.owner i,h₂⟩ := by
    subst j'
    rfl
  exact ⟨same,same_request _ _ same _ _⟩

def router (prep : d.Prepared E) (a₀ : (Catalog board R U E M u)) (e : Equiv.Perm (Cell b ⊕ P))
    (bij : Function.Bijective (column d ∘ e))
    (cols : ∀ i, (column d (e i)).2.1 = d.owner i) :
    Route (pool a₀) (Cell b ⊕ P) (Packet (Word u) k H) (Fin k × Fin B) u h S J where
  active := univ
  site := d.owner
  mem := fun _ => mem_univ _
  word := id
  bij := ⟨fun _ _ e => Subtype.ext e, fun x => ⟨⟨x,mem_univ _⟩,rfl⟩⟩
  col := Equiv.ofBijective (column d ∘ e) bij
  addr := fun a => input d _ (permitted prep a)
  owner := fun a => SimplexTaperPacketNative.input_owner d _ (permitted prep a)
  target := cols
  read := fun a b' i h => congrArg _ (request_local prep a b' i h).2

def row_weights (prep : d.Prepared E) (a₀ : (Catalog board R U E M u)) :
    {t : ∀ x, (pool a₀).OptionAt x → Coeff // ∀ a : Pick (pool a₀),
      weight (W := pool a₀) univ t a = ∏ i, marker d _ (permitted prep a) i} := by
  apply collect (W := pool a₀) d.owner (fun a => marker d _ (permitted prep a))
  intro a b' i h
  obtain ⟨h₁,h₂⟩ := request_local prep a b' i h
  unfold marker
  rw [h₁,h₂]

variable [DecidableEq P]

private theorem agree_sums {X K : Type} [AddCommMonoid K] {a b : Fintype X} (F : X → K) :
    (@Finset.univ X a).sum F = (@Finset.univ X b).sum F := by
  rw [Subsingleton.elim a b]

set_option maxHeartbeats 500000 in
def start (prep : d.Prepared E) (a₀ : (Catalog board R U E M u)) (g : Fin u → Fin h) (r : ℕ) :
    Σ (route : Route (pool a₀) (Cell b ⊕ P) (Packet (Word u) k H) (Fin k × Fin B) u h S J)
      (weights : ∀ x, (pool a₀).OptionAt x → Coeff),
      {A : Pick (pool a₀) → Matrix ((Cell b ⊕ P) ⊕ Empty) ((Cell b ⊕ P) ⊕ Empty) Coeff //
      Fits route (data d g) r A ∧ route.active = univ ∧
      SimplexOffsetRecovery.total board R U E d.primary d.form M =
        join (W := pool a₀) route.active weights A A} := by
  obtain ⟨e,bij,cols⟩ := alignment prep
  let route := router prep a₀ e bij cols
  let N (a : Pick (pool a₀)) := (rawMatrix d g r _ (permitted prep a)).submatrix id e
  obtain ⟨t,ht⟩ := row_weights prep a₀
  refine ⟨route,t,fun a => extend (N a),root_fit route (data d g) r N (fun _ _ _ => rfl),rfl,?_⟩
  let f (a : Pick (pool a₀)) :=
    SimplexOffsetRecovery.marked d.primary (demand a) (d.form (grid a))
  have hm (a : Pick (pool a₀)) :
      f a = weight (W := pool a₀) univ t a * (N a).det ^ 2 := by
    rw [ht]
    exact SimplexTaperPacketNative.marked_eq_reindex d g r _ (permitted prep a) e
  have h₀ : SimplexOffsetRecovery.total board R U E d.primary d.form M = ∑ a, f a := by
    refine (marked_sum board R U E (SimplexOffsetDegrees.label (Word u)) d.primary d.form M).trans ?_
    exact agree_sums f
  exact h₀.trans (root_join (W := pool a₀) f N t hm)

theorem root (prep : d.Prepared E) (a₀ : (Catalog board R U E M u)) (g : Fin u → Fin h) (r : ℕ) :
    ∃ (route : Route (pool a₀) (Cell b ⊕ P) (Packet (Word u) k H) (Fin k × Fin B) u h S J)
      (weights : ∀ x, (pool a₀).OptionAt x → Coeff)
      (A : Pick (pool a₀) → Matrix ((Cell b ⊕ P) ⊕ Empty) ((Cell b ⊕ P) ⊕ Empty) Coeff),
      Fits route (data d g) r A ∧ route.active = univ ∧
      SimplexOffsetRecovery.total board R U E d.primary d.form M =
        join (W := pool a₀) route.active weights A A := by
  obtain ⟨route,t,A,h⟩ := start prep a₀ g r
  exact ⟨route,t,A,h⟩

end
end Sudoku.Frontier.SimplexCallRoot

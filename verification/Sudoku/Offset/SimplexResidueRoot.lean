import Sudoku.Offset.SimplexCallRoot
import Sudoku.Offset.SimplexCallChange

/-! The initial marker polynomials, selection matrices and local weights
have integer coefficients. A traversal can use their images in any
commutative coefficient ring. The rational count is a specification for
the answer and is never an input to the modular traversal. -/

namespace Sudoku.Frontier.SimplexResidueRoot
open Finset Polynomial SimplexCall SimplexCallRoot SimplexBandCatalog SimplexOffsetPacking
open SimplexTaperPacket (Word)
open SimplexTaperShellPoly (Key)
open SimplexTaperPacketOrigin (mask)
open SimplexTaperPacketNative (column input data marker rawMatrix)
open scoped Classical
noncomputable section

abbrev Z := ℤ[X][X]

def toQ : Z →+* ℚ[X][X] := mapRingHom (mapRingHom (Int.castRingHom ℚ))

private def nums (p : ℚ[X]) : ℤ[X] :=
  .ofFinsupp (.ofCoeff (p.toFinsupp.coeff.mapRange Rat.num (by simp)))

private theorem nums_zero : nums 0 = 0 := by
  ext i
  change ((0 : ℚ[X]).coeff i).num = (0 : ℤ[X]).coeff i
  simp

/-- This projection is used only in the specification of the integral
answer. On the image of the integer join it is a left inverse. -/
def integral (p : ℚ[X][X]) : Z :=
  .ofFinsupp (.ofCoeff (p.toFinsupp.coeff.mapRange nums nums_zero))

theorem integral_toQ (p : Z) : integral (toQ p) = p := by
  ext i j
  change (((toQ p).coeff i).coeff j).num = (p.coeff i).coeff j
  simp [toQ, coeff_map]

variable {b u h S J k B H : ℕ} {P : Type} [Fintype P]
    {board : Board b} {R U E M : Finset (Candidate b)}

def total [DecidableEq P] (board : Board b) (R U E : Finset (Candidate b))
    (w : Cell b ⊕ P → ℕ)
    (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ[X]) (M : Finset (Candidate b)) : Z :=
  integral (SimplexOffsetRecovery.total board R U E w A M)

theorem empty [DecidableEq P] (w : Cell b ⊕ P → ℕ)
    (A : Completion b → Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ[X])
    (none : IsEmpty (Catalog board R U E M u)) : total board R U E w A M = 0 := by
  rw [total, SimplexCallRoot.empty w A none, ← map_zero toQ, integral_toQ]

variable {d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u k B H}

section Data
variable (d : SimplexOffset.Routing (Cell b ⊕ P) (Key h S J) u k B H) (g : Fin u → Fin h)

def dataZ : Data Z (Packet (Word u) k H) (Fin k × Fin B) u h where
  U := Matrix.of fun p q => if d.layout.hit p q then C (X ^ d.layout.payloadDegree p q) else 0
  g := g
  a := 1
  v := fun p => mask Z p.1
  w := fun _ => 0

omit [Fintype P] in
theorem dataZ_map : (dataZ d g).change toQ = data d g := by
  have hu : (dataZ d g).U.map toQ = (data d g).U := by
    apply Matrix.ext
    intro p q
    by_cases hp : d.layout.hit p q
    · simp [dataZ, data, hp, SimplexOffset.Buckets.payload, toQ]
    · simp [dataZ, data, hp, SimplexOffset.Buckets.payload, toQ]
  have ha : toQ ∘ (dataZ d g).a = (data d g).a := by funext i; simp [dataZ, data]
  have hv : (fun p => toQ ∘ (dataZ d g).v p) = (data d g).v := by
    funext p i
    simp [dataZ, data, mask, apply_ite toQ]
  have hw : (fun p => toQ ∘ (dataZ d g).w p) = (data d g).w := by funext p i; simp [dataZ, data]
  rw [Data.change, hu, ha, hv, hw]
  rfl

def markerZ (v : Cell b ⊕ P → Cell b ⊕ P) (hv : d.supported v) (i : Cell b ⊕ P) : Z :=
  X ^ d.primary (v i) * C (X ^ (2*d.layout.rowDegree (d.pick v hv i)))

omit [Fintype P] in
theorem markerZ_map (v : Cell b ⊕ P → Cell b ⊕ P) (hv : d.supported v) (i : Cell b ⊕ P) :
    toQ (markerZ d v hv i) = marker d v hv i := by
  simp [markerZ, marker, toQ]

end Data

def weightsZ (prep : d.Prepared E) (z : Catalog board R U E M u) :
    {t : ∀ x, (pool z).OptionAt x → Z // ∀ a : Pick (pool z),
      weight (W := pool z) univ t a = ∏ i, markerZ d _ (permitted prep a) i} := by
  apply SimplexCallRoot.collect (W := pool z) d.owner (fun a => markerZ d _ (permitted prep a))
  intro a b' i h
  obtain ⟨h₁,h₂⟩ := request_local prep a b' i h
  unfold markerZ
  rw [h₁,h₂]

variable [DecidableEq P]

def matrixZ (prep : d.Prepared E) (g : Fin u → Fin h) (r : ℕ)
    (e : Equiv.Perm (Cell b ⊕ P)) (a : Catalog board R U E M u) :=
  ((dataZ d g).mat S J r).submatrix (input d _ (permitted prep a)) (column d ∘ e)

omit [DecidableEq P] in
theorem matrixZ_map (prep : d.Prepared E) (g : Fin u → Fin h) (r : ℕ)
    (e : Equiv.Perm (Cell b ⊕ P)) (a : Catalog board R U E M u) :
    (matrixZ prep g r e a).map toQ = (rawMatrix d g r _ (permitted prep a)).submatrix id e := by
  unfold matrixZ
  rw [← Matrix.submatrix_map, Data.map_mat, dataZ_map]
  rfl

private theorem agree_sums {X K : Type} [AddCommMonoid K] {a b : Fintype X} (F : X → K) :
    (@Finset.univ X a).sum F = (@Finset.univ X b).sum F := by
  rw [Subsingleton.elim a b]

set_option maxHeartbeats 500000 in
theorem joinZ_map (prep : d.Prepared E) (z : Catalog board R U E M u)
    (g : Fin u → Fin h) (r : ℕ) (e : Equiv.Perm (Cell b ⊕ P)) :
    toQ (join (W := pool z) univ (weightsZ prep z).val
      (fun a => extend (matrixZ prep g r e a)) (fun a => extend (matrixZ prep g r e a))) =
    SimplexOffsetRecovery.total board R U E d.primary d.form M := by
  let t (x : (pool z).X) (a : (pool z).OptionAt x) := toQ ((weightsZ prep z).val x a)
  let N (a : Pick (pool z)) := (matrixZ prep g r e a).map toQ
  let f (a : Pick (pool z)) :=
    SimplexOffsetRecovery.marked d.primary (demand a) (d.form (grid a))
  have hw (a : Pick (pool z)) :
      weight (W := pool z) univ t a = ∏ i, marker d _ (permitted prep a) i := by
    have eq := congrArg toQ ((weightsZ prep z).property a)
    simpa only [weight, map_prod, markerZ_map, t] using eq
  have hm (a : Pick (pool z)) :
      f a = weight (W := pool z) univ t a * (N a).det ^ 2 := by
    unfold N
    rw [hw, matrixZ_map prep g r e a]
    exact SimplexTaperPacketNative.marked_eq_reindex d g r _ (permitted prep a) e
  have h₀ : SimplexOffsetRecovery.total board R U E d.primary d.form M = ∑ a, f a := by
    refine (marked_sum board R U E (SimplexOffsetDegrees.label (Word u)) d.primary d.form M).trans ?_
    exact agree_sums f
  rw [map_join]
  exact (h₀.trans (root_join (W := pool z) f N t hm)).symm

theorem toQ_total (prep : d.Prepared E) (g : Fin u → Fin h) :
    toQ (total board R U E d.primary d.form M) =
      SimplexOffsetRecovery.total board R U E d.primary d.form M := by
  rcases isEmpty_or_nonempty (Catalog board R U E M u) with none | pos
  · rw [empty d.primary d.form none, SimplexCallRoot.empty d.primary d.form none, map_zero]
  obtain ⟨z⟩ := pos
  rw [total, ← joinZ_map prep z g 1 (Equiv.refl _), integral_toQ]

def startZ (prep : d.Prepared E) (z : Catalog board R U E M u) (g : Fin u → Fin h) (r : ℕ) :
    Σ (route : Route (pool z) (Cell b ⊕ P) (Packet (Word u) k H) (Fin k × Fin B) u h S J)
      (weights : ∀ x, (pool z).OptionAt x → Z),
      {A : Pick (pool z) → Matrix ((Cell b ⊕ P) ⊕ Empty) ((Cell b ⊕ P) ⊕ Empty) Z //
      Fits route (dataZ d g) r A ∧ route.active = univ ∧
      total board R U E d.primary d.form M = join (W := pool z) route.active weights A A} := by
  obtain ⟨e,bij,cols⟩ := alignment prep
  let route := router prep z e bij cols
  let N (a : Pick (pool z)) := matrixZ prep g r e a
  refine ⟨route,(weightsZ prep z).val,fun a => extend (N a),
    root_fit route (dataZ d g) r N (fun _ _ _ => rfl), rfl, ?_⟩
  rw [total, ← joinZ_map prep z g r e, integral_toQ]
  rfl

private def reduceSite {W : Pool} {I L : Type} [Fintype I] [CommRing L]
    (site : I → W.X) (F : Pick W → I → Z)
    (φ : Z →+* L) (x : W.X) (v : W.OptionAt x) : L :=
  ∏ i ∈ univ.filter (fun i => site i = x), φ (F (Function.update W.base x v) i)

private theorem reduceSite_eq {W : Pool} {I L : Type} [Fintype I] [CommRing L]
    (site : I → W.X) (F : Pick W → I → Z)
    (hF : ∀ a b : Pick W, ∀ i, a (site i) = b (site i) → F a i = F b i)
    (φ : Z →+* L) :
    reduceSite site F φ = fun x v => φ ((SimplexCallRoot.collect site F hF).val x v) := by
  funext x v
  unfold reduceSite SimplexCallRoot.collect
  dsimp only
  rw [map_prod]

/-- Reduce each marker before multiplying all the factors at a site. -/
def reducedWeights (prep : d.Prepared E) (z : Catalog board R U E M u)
    {L : Type} [CommRing L] (φ : Z →+* L) :=
  reduceSite (W := pool z) d.owner (fun a => markerZ d _ (permitted prep a)) φ

omit [DecidableEq P] in
theorem reducedWeights_eq (prep : d.Prepared E) (z : Catalog board R U E M u)
    {L : Type} [CommRing L] (φ : Z →+* L) :
    reducedWeights prep z φ = fun x v => φ ((weightsZ prep z).val x v) := by
  exact reduceSite_eq (W := pool z) d.owner (fun a => markerZ d _ (permitted prep a)) _ φ

/-- Reduce the packet factors before taking any matrix products. -/
def selected {W : Pool} {I T F L : Type} [CommRing L]
    (route : Route W I T F u h S J) (D : Data L T F u h) (r : ℕ) (a : Pick W) :=
  extend ((D.mat S J r).submatrix (route.addr a) route.col)

theorem selected_eq {W : Pool} {I T F L : Type} [CommRing L]
    {route : Route W I T F u h S J} {D : Data L T F u h} {r : ℕ}
    {A : Pick W → Matrix (I ⊕ Empty) (I ⊕ Empty) L} (fit : Fits route D r A) :
    selected route D r = A := by
  funext a
  apply Matrix.ext
  rintro (i|i) (j|j)
  · exact (fit.main a i j).symm
  all_goals contradiction

/-- All products are evaluated over the target coefficient ring.
The integer join in the specification need not be computed. -/
def start (prep : d.Prepared E) (z : Catalog board R U E M u) (g : Fin u → Fin h) (r : ℕ)
    {L : Type} [CommRing L] (φ : Z →+* L) :
    Σ (route : Route (pool z) (Cell b ⊕ P) (Packet (Word u) k H) (Fin k × Fin B) u h S J)
      (weights : ∀ x, (pool z).OptionAt x → L),
      {A : Pick (pool z) → Matrix ((Cell b ⊕ P) ⊕ Empty) ((Cell b ⊕ P) ⊕ Empty) L //
      Fits route ((dataZ d g).change φ) r A ∧ route.active = univ ∧
      φ (total board R U E d.primary d.form M) = join (W := pool z) route.active weights A A} := by
  obtain ⟨e,bij,cols⟩ := alignment prep
  let route := router prep z e bij cols
  let N (a : Pick (pool z)) := matrixZ prep g r e a
  have fit := (root_fit route (dataZ d g) r N (fun _ _ _ => rfl)).change φ
  refine ⟨route, reducedWeights prep z φ, selected route ((dataZ d g).change φ) r, ?_, rfl, ?_⟩
  · rw [selected_eq fit]
    exact fit
  rw [total, ← joinZ_map prep z g r e, integral_toQ, map_join, reducedWeights_eq, selected_eq fit]
  rfl

end
end Sudoku.Frontier.SimplexResidueRoot

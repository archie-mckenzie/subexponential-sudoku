import Sudoku.Offset.SimplexJets

/-! Concrete coefficient arrays for nested Taylor arithmetic. A product
uses only the triangular convolution. The determinant identity allows
the two matrices to have different inherited border sizes. -/
namespace Sudoku.Frontier.SimplexJetArrays
open SimplexJets Finset Polynomial
noncomputable section

variable {K : Type*} [CommRing K] {H : ℕ}

def pack (z : Jet K H) : Fin H → K := fun j => SimplexJets.coeff z j.val

def unpack (v : Fin H → K) : Jet K H :=
  AdjoinRoot.mk (X ^ H) (∑ j, C (v j) * X ^ j.val)

theorem pack_unpack (v : Fin H → K) : pack (unpack v) = v := by
  funext j
  rw [pack, unpack, coeff_mk _ j.isLt]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]

theorem pack_injective : Function.Injective (pack (K := K) (H := H)) := by
  intro z y h
  exact SimplexJets.ext z y (fun j hj => congrFun h ⟨j,hj⟩)

theorem unpack_pack (z : Jet K H) : unpack (pack z) = z :=
  pack_injective (pack_unpack _)

def uniform (x : K) : Fin H → K := fun j => if j.val = 0 then x else 0

theorem pack_const (x : K) :
    pack (algebraMap K (Jet K H) x) = uniform x := by
  funext j
  change SimplexJets.coeff (H := H) (AdjoinRoot.mk (X^H) (C x)) j.val = _
  rw [coeff_mk _ j.isLt, Polynomial.coeff_C]
  rfl

theorem pack_eps (K : Type*) [CommRing K] (H : ℕ) :
    pack (eps K H) = fun j => if j.val = 1 then 1 else 0 := by
  funext j
  change SimplexJets.coeff (H := H) (AdjoinRoot.mk (X^H) X) j.val = _
  rw [coeff_mk _ j.isLt, Polynomial.coeff_X]
  split_ifs <;> first | rfl | omega

theorem pack_add (z y : Jet K H) : pack (z+y) = pack z + pack y :=
  funext fun _ => SimplexJets.coeff_add _ _ _

def convolution (v w : Fin H → K) (j : Fin H) :=
  ∑ k : Fin (j.val + 1),
    v ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩ * w ⟨j.val - k.val, by omega⟩

theorem pack_mul (z y : Jet K H) : pack (z*y) = convolution (pack z) (pack y) := by
  funext j
  rw [pack, SimplexJets.coeff_mul _ _ j.isLt]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => SimplexJets.coeff z a * SimplexJets.coeff y b) j.val,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- One multiplication and one addition per summand, starting at zero. -/
def convolutionOps (H : ℕ) := ∑ j : Fin H, 2 * (j.val + 1)

theorem convolution_bound (H : ℕ) : convolutionOps H ≤ 2 * H ^ 2 := by
  calc
    _ ≤ ∑ _j : Fin H, 2 * H := sum_le_sum (fun j _ => Nat.mul_le_mul_left 2 j.isLt)
    _ = _ := by simp; ring

/-- Worst-case operations in the ring below all truncated layers,
with one primitive operation at the bottom. -/
def towerOps : List ℕ → ℕ
  | [] => 1
  | h :: hs => (h + convolutionOps h) * towerOps hs

theorem tower_bound (hs : List ℕ) (B : ℕ) (hb : ∀ h ∈ hs, h ≤ B) :
    towerOps hs ≤ (B + 2 * B ^ 2) ^ hs.length := by
  induction hs with
  | nil => simp [towerOps]
  | cons h hs ih =>
    have hd : h ≤ B := hb h (List.mem_cons_self ..)
    rw [towerOps, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add hd
      ((convolution_bound h).trans (by gcongr))) (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))


variable [Algebra ℚ K] {I : Type} [Fintype I]

def recover (t : I → ℚ) (H : ℕ) (v : I → Fin H → K) :=
  ∑ i, ∑ j : Fin H, v i j * algebraMap ℚ K (eval 0 (kernel t H i j.val))

theorem recover_eq (t : I → ℚ) (H : ℕ) (z : I → Jet K H) :
    recover t H (fun i => pack (z i)) = reconstruct t H z := by
  unfold recover reconstruct
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- Two operations per input coefficient when the rational weights are supplied. -/
theorem recover_ops (I : Type) [Fintype I] (H : ℕ) :
    (∑ _i : I, ∑ _j : Fin H, (2 : ℕ)) = 2 * Fintype.card I * H := by
  simp
  ring

variable {A B E : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

def paired (s : Finset A) (w : A → K) (M : A → Matrix B B K)
    (N : A → Matrix E E K) : K :=
  ∑ a ∈ s, w a * (M a).det * (N a).det

omit [Algebra ℚ K] in
theorem paired_map {S : Type*} [CommRing S] (φ : K →+* S)
    (s : Finset A) (w : A → K) (M : A → Matrix B B K) (N : A → Matrix E E K) :
    φ (paired s w M N) =
      paired s (fun a => φ (w a)) (fun a => (M a).map φ) (fun a => (N a).map φ) := by
  simp only [paired, map_sum, map_mul, RingHom.map_det]
  rfl

omit [Algebra ℚ K] in
theorem paired_le (s : Finset A) (w : A → K) (M : A → Matrix B B K[X])
    (N : A → Matrix E E K[X]) (d e : ℕ)
    (hm : ∀ a ∈ s, (M a).det.natDegree ≤ d)
    (hn : ∀ a ∈ s, (N a).det.natDegree ≤ e) :
    (paired s (fun a => C (w a)) M N).natDegree ≤ d + e := by
  refine natDegree_sum_le_of_forall_le _ _ fun a ha =>
    natDegree_mul_le.trans (Nat.add_le_add ?_ (hn a ha))
  exact (natDegree_C_mul_le _ _).trans (hm a ha)

/-- Only the deformed target entries need a degree estimate. This
formula transports both determinants and the outer sum to each node. -/
theorem recover_paired (t : I → ℚ) (ht : Function.Injective t) (H : ℕ)
    (s : Finset A) (w : A → K) (M : A → Matrix B B K[X]) (N : A → Matrix E E K[X])
    (d e : ℕ) (hm : ∀ a ∈ s, (M a).det.natDegree ≤ d)
    (hn : ∀ a ∈ s, (N a).det.natDegree ≤ e) (bound : d + e < Fintype.card I * H) :
    reconstruct t H (fun i =>
      paired s (fun a => algebraMap K (Jet K H) (w a))
        (fun a => (M a).map (jet H (algebraMap ℚ K (t i))))
        (fun a => (N a).map (jet H (algebraMap ℚ K (t i))))) =
    paired s w (fun a => (M a).map (evalRingHom 0))
      (fun a => (N a).map (evalRingHom 0)) := by
  have h := reconstruct_eq t ht H _ ((paired_le s w M N d e hm hn).trans_lt bound)
  have node (i : I) := paired_map (jet H (algebraMap ℚ K (t i))).toRingHom s
    (fun a => C (w a)) M N
  have zero := paired_map (evalRingHom 0) s (fun a => C (w a)) M N
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, jet_C] at node
  simp only [show ∀ a : K, (evalRingHom 0) (C a) = a from fun _ => eval_C] at zero
  simp_rw [node] at h
  exact h.trans zero

end
end Sudoku.Frontier.SimplexJetArrays

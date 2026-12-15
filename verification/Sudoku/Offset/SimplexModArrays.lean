import Sudoku.Offset.SimplexModProgram
import Sudoku.Offset.SimplexJetArrays

/-! Arithmetic on nested coefficient arrays with modular leaves. Each
layer uses a triangular convolution for multiplication and pointwise
addition or subtraction. The counter adds the charges of all recursive
operations on the lower layers. -/
namespace Sudoku.Frontier.SimplexModArrays
open Finset SimplexJets SimplexJetArrays SimplexModProgram
noncomputable section

structure Machine (K : Type) [CommRing K] where
  Word : Type
  read : Word → K
  encode : K → Word
  read_encode : ∀ x, read (encode x) = x
  op : Op → Word → Word → Word × ℕ
  budget : ℕ
  correct : ∀ g x y, read (op g x y).1 = applyOp g (read x) (read y)
  bounded : ∀ g x y, (op g x y).2 ≤ budget

variable {K : Type} [CommRing K] {m B : ℕ}

def residues (pos : 0 < m) (hm : m < 2^B) : Machine (ZMod m) where
  Word := Fin m
  read := SimplexModBits.value
  encode := fun x => ⟨x.val, by
    let : NeZero m := ⟨pos.ne'⟩
    exact ZMod.val_lt x⟩
  read_encode := fun x => by
    let : NeZero m := ⟨pos.ne'⟩
    exact ZMod.natCast_zmod_val x
  op := operate B
  budget := 8*(B+1)^2
  correct := fun g x y => (operate_spec hm g x y).1
  bounded := fun g x y => (operate_spec hm g x y).2

namespace Machine
variable (M : Machine K)

def dot : (n : ℕ) → (Fin n → M.Word) → (Fin n → M.Word) → M.Word × ℕ
  | 0, _, _ => (M.encode 0,0)
  | n+1, a, b =>
    let r := dot n (fun i => a i.succ) (fun i => b i.succ)
    let p := M.op .mul (a 0) (b 0)
    let s := M.op .add p.1 r.1
    (s.1, p.2 + s.2 + r.2)

theorem dot_spec (n : ℕ) (a b : Fin n → M.Word) :
    M.read (M.dot n a b).1 = ∑ i, M.read (a i) * M.read (b i) ∧
    (M.dot n a b).2 ≤ 2*n*M.budget := by
  induction n with
  | zero => simp [dot,M.read_encode]
  | succ n ih =>
    obtain ⟨eq,le⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
    rw [dot]
    dsimp only
    constructor
    · rw [M.correct,M.correct,eq,Fin.sum_univ_succ]
      rfl
    · exact (Nat.add_le_add (Nat.add_le_add (M.bounded _ _ _) (M.bounded _ _ _)) le).trans
        (by ring_nf; exact le_rfl)

variable {H : ℕ}

def coeffOp (g : Op) (a b : Fin H → M.Word) (j : Fin H) : M.Word × ℕ :=
  match g with
  | .mul => M.dot (j.val+1) (fun i => a ⟨i.val,by omega⟩) (fun i => b ⟨j.val-i.val,by omega⟩)
  | .add => M.op .add (a j) (b j)
  | .sub => M.op .sub (a j) (b j)

def decode (a : Fin H → M.Word) := unpack (fun i => M.read (a i))

theorem coeff_correct (g : Op) (a b : Fin H → M.Word) (j : Fin H) :
    M.read (M.coeffOp g a b j).1 = pack (applyOp g (M.decode a) (M.decode b)) j := by
  cases g with
  | add => rw [coeffOp, M.correct, applyOp, applyOp, pack_add, decode, decode, pack_unpack,
      pack_unpack]; rfl
  | sub =>
    have h : pack (M.decode a - M.decode b) = pack (M.decode a) - pack (M.decode b) := by
      rw [eq_sub_iff_add_eq, ← pack_add,sub_add_cancel]
    rw [coeffOp, M.correct, applyOp, applyOp,h,decode,decode,pack_unpack,pack_unpack]
    rfl
  | mul =>
    rw [coeffOp,(dot_spec ..).1,applyOp,pack_mul,decode,decode,pack_unpack,pack_unpack]
    rfl

theorem coeff_bounded (g : Op) (a b : Fin H → M.Word) :
    (∑ j, (M.coeffOp g a b j).2) ≤ (H + convolutionOps H)*M.budget := by
  cases g with
  | mul =>
    rw [Nat.add_mul,convolutionOps,Finset.sum_mul]
    exact (sum_le_sum (fun j _ => (M.dot_spec _ _ _).2)).trans (Nat.le_add_left _ _)
  | add | sub =>
    apply le_trans (b := ∑ _j : Fin H, M.budget)
    · exact sum_le_sum fun j _ => M.bounded _ _ _
    · rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      gcongr
      omega

def layer (H : ℕ) : Machine (Jet K H) where
  Word := Fin H → M.Word
  read := M.decode
  encode := fun z i => M.encode (pack z i)
  read_encode := fun z => by simp only [decode,M.read_encode,unpack_pack]
  op := fun g a b => (fun j => (M.coeffOp g a b j).1, ∑ j, (M.coeffOp g a b j).2)
  budget := (H + convolutionOps H)*M.budget
  correct := fun g a b => by
    simp only [decode,coeff_correct,unpack_pack]
  bounded := M.coeff_bounded

end Machine

structure Tower where
  scalar : Type
  ring : CommRing scalar
  arithmetic : @Machine scalar ring

attribute [local instance] Tower.ring

def tower (M : Machine K) : List ℕ → Tower
  | [] => ⟨K,inferInstance,M⟩
  | H :: hs =>
    let T := tower M hs
    ⟨Jet T.scalar H,inferInstance,T.arithmetic.layer H⟩

theorem tower_budget (M : Machine K) (hs : List ℕ) :
    (tower M hs).arithmetic.budget = towerOps hs * M.budget := by
  induction hs with
  | nil => simp [tower,towerOps]
  | cons H hs ih =>
    change (H+convolutionOps H)*(tower M hs).arithmetic.budget = _
    rw [ih,towerOps,Nat.mul_assoc]

theorem width_bound (pos : 0 < m) (hm : m < 2^B) (hs : List ℕ) (U : ℕ)
    (hu : ∀ H ∈ hs, H ≤ U) :
    (tower (residues pos hm) hs).arithmetic.budget ≤
      (U+2*U^2)^hs.length * (8*(B+1)^2) := by
  rw [tower_budget]
  exact Nat.mul_le_mul_right _ (tower_bound hs U hu)

end
end Sudoku.Frontier.SimplexModArrays

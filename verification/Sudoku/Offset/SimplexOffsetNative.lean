import Sudoku.Offset.SimplexOffset
import Sudoku.Offset.SimplexOffsetLayout

/-!
Offset routing for native board columns, with arbitrary padding.
A bounded owner load in each assigned bin gives a rectangular packet
matrix. Its two extracted coefficients count exactly the requested
solutions, including under additional deletion queries.
-/
namespace Sudoku.Frontier.SimplexOffset

open Finset Polynomial SimplexOffsetBits SimplexOffsetPacking SimplexOffsetLayout
open CauchyJoin ThirdDigitJoin
open SimplexTaperRecovery (padded)
open scoped Classical
noncomputable section

abbrev Slot (A : Type) (u K B : ℕ) := ((Word u × A) × Fin K) × Fin B

/-- The packet data are fixed for the whole catalogue, including all
padding requests. -/
structure Routing (T A : Type) (u K B H : ℕ) where
  owner : T → Word u
  owners : T → Finset (Word u)
  f : T ↪ Slot A u K B
  code : (Word u × A) ↪ Fin K
  packet : Request owners → Packet (Word u) K H
  hx : ∀ r, (packet r).1 = SimplexOffsetBits.xor r.2.val (f r.1).1.1.1
  ho : ∀ r, (packet r).2.1.val = (f r.1).1.2.val + K - (code (f r.1).1.1).val
  hi : ∀ r r', packet r = packet r' → (f r.1).1.2 = (f r'.1).1.2 → r = r'

namespace Routing

variable {T A : Type} {u K B H : ℕ}

theorem of_load [Fintype T] [DecidableEq A] (owner : T → Word u)
    (owners : T → Finset (Word u)) (f : T ↪ Slot A u K B)
    (code : (Word u × A) ↪ Fin K)
    (load : ∀ x z, (univ.filter fun t => x ∈ owners t ∧ (f t).1 = z).card ≤ H) :
    ∃ d : Routing T A u K B H, d.owner = owner ∧ d.owners = owners ∧
        d.f = f ∧ d.code = code := by
  obtain ⟨p,hx,ho,hi⟩ := SimplexOffsetPacking.layout owners f load code
    SimplexOffsetBits.xor Prod.fst SimplexOffsetBits.xor_left
  exact ⟨⟨owner,owners,f,code,p,hx,ho,hi⟩,rfl,rfl,rfl,rfl⟩

variable (d : Routing T A u K B H)

def layout := packed d.owners d.f d.code d.packet d.ho d.hi

def input (r : Request d.owners) : Word u := r.2.val

theorem align (r : Request d.owners) : (d.layout.packet r).1 =
    SimplexOffsetBits.xor (d.input r) (d.layout.coord (d.layout.tgt r)).1 := d.hx r

def supported (v : T → T) : Prop := ∀ i, d.owner i ∈ d.owners (v i)

def pick (v : T → T) (h : d.supported v) (i : T) : Request d.owners :=
  ⟨v i,d.owner i,h i⟩

def primary : T → ℕ := d.layout.hamming ∘ d.f

def secondary : T → ℕ := d.layout.targetDegree ∘ d.f

def root (v : T → T) : Matrix T T ℚ[X] :=
  if h : d.supported v then d.layout.matrix d.input Prod.fst (d.pick v h) d.f else 0

theorem root_factor [Fintype A] (v : T → T) (h : d.supported v) :
    d.root v = (d.layout.rows (d.layout.kernel d.input Prod.fst) *
      d.layout.lift).submatrix (d.pick v h) d.f := by
  rw [root, dite_eq_left h, Buckets.matrix_factor]

theorem triangular (v : T → T) (h : d.supported v) :
    SimplexOffsetRecovery.Triangular d.primary d.secondary v (d.root v) := by
  rw [root, dite_eq_left h]
  exact d.layout.triangular d.input Prod.fst d.align (d.pick v h) d.f v fun _ => rfl

section Native

variable {b : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (d : Routing (Cell b ⊕ P) A u K B H)
    (board : Board b) (R U E : Finset (Candidate b))

def form (f : Completion b) : Matrix (Cell b ⊕ P) (Cell b ⊕ P) ℚ[X] :=
  d.root (padded P f)

/-- Every permitted request has a packet. It suffices to check the
catalogue before any of the extra deletion queries. -/
def covers : Prop :=
  ∀ f, LeftOK board R U E f → ∀ i, d.owner i ∈ d.owners (padded P f i)

theorem count (h : d.covers board R U E) (M : Finset (Candidate b)) :
    ((SimplexOffsetRecovery.total board R U E d.primary d.form M).coeff
        (∑ i, d.primary i)).coeff (2 * ∑ i, d.secondary i) =
      ((univ.filter (fun f => Joint board R U f ∧ candidateSet f ⊆ E ∩ M)).card : ℚ) :=
  SimplexOffsetRecovery.count board R U E d.primary d.secondary d.form
    (fun f hf => d.triangular _ (h f hf)) M

theorem correct (h : d.covers board R U E) :
    let out := SimplexOffsetRecovery.recover board R U E d.primary d.secondary d.form
    (∀ f, out.1 = some f → Joint board R U f ∧ candidateSet f ⊆ E) ∧
    (out.1.isSome = true ↔ ∃ f, Joint board R U f ∧ candidateSet f ⊆ E) ∧
    out.2 ≤ 1 + b^6 :=
  SimplexOffsetRecovery.correct board R U E d.primary d.secondary d.form
    (fun f hf => d.triangular _ (h f hf))

theorem raw (h : d.covers board ∅ ∅ univ) :
    let out := SimplexOffsetRecovery.recover board ∅ ∅ univ d.primary d.secondary d.form
    (∀ f, out.1 = some f → IsSolution board f) ∧
    (out.1.isSome = true ↔ ∃ f, IsSolution board f) ∧ out.2 ≤ 1 + b^6 :=
  SimplexOffsetRecovery.raw board d.primary d.secondary d.form
    (fun f hf => d.triangular _ (h f hf))

end Native
end Routing
end
end Sudoku.Frontier.SimplexOffset

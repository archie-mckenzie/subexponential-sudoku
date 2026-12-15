import Sudoku.Offset.SimplexColorPair
import Sudoku.Offset.OffsetVec
import Sudoku.Offset.OffsetPow
import Sudoku.Offset.OffsetTest

/-! An explicit order for the balanced colorings of the auxiliary indices.
Scan all pairs of binary words and retain exactly the balanced ones. The
unfiltered scan has at most the square of the retained length, since every
word paired with itself survives. -/

namespace Sudoku.Frontier.Offset.BorderColors
open SimplexColorPair SimplexBlockSplit Fintype
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

abbrev bound (n : ℕ) := 2^n * 2^n

def one (e : Fin (card A) ≃ A) : Fin (2^card A) ≃ (A → Bool) :=
  finFunctionFinEquiv.symm.trans (e.arrowCongr finTwoEquiv)

def raw (e : Fin (card A) ≃ A) :
    Fin (bound (card A)) ≃ (A → Bool) × (A → Bool) :=
  finProdFinEquiv.symm.trans ((one e).prodCongr (one e))

variable [DecidableEq A]

theorem power_le (e : Fin (card A) ≃ A) :
    2^card A ≤ card (Pair A) := by
  let f : Fin (2^card A) → Pair A := fun i => ⟨(one e i,one e i),fun _ => rfl⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f
    (fun _ _ h => (one e).injective (congrArg (fun p : Pair A => p.val.1) h))

def good (e : Fin (card A) ≃ A) (p : Fin (bound (card A))) : Bool :=
  decide (Balanced (raw e p))

def codes (e : Fin (card A) ≃ A) : List (Fin (bound (card A))) :=
  (List.finRange (bound (card A))).filter (good e)

omit [DecidableEq A] in
theorem mem_codes (e : Fin (card A) ≃ A) (p : Fin (bound (card A))) :
    p ∈ codes e ↔ Balanced (raw e p) := by simp [codes,good]

def order (e : Fin (card A) ≃ A) : Fin (codes e).length ≃ Pair A := by
  let f : Fin (codes e).length → Pair A := fun j =>
    ⟨raw e ((codes e).get j), (mem_codes e _).mp (List.get_mem _ _ )⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have eg : (codes e).get i = (codes e).get j := (raw e).injective (congrArg Subtype.val h)
    exact (List.nodup_finRange _ |>.filter (good e)).get_inj_iff.mp eg
  · rintro ⟨p,hp⟩
    have h := (mem_codes e ((raw e).symm p)).mpr (by simpa using hp)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
    refine ⟨j,Subtype.ext ?_⟩
    change raw e ((codes e).get j) = p
    rw [hj,Equiv.apply_symm_apply]

theorem length (e : Fin (card A) ≃ A) : (codes e).length = card (Pair A) := by
  simpa using Fintype.card_congr (order e)

/-- The rank reads the indicated surviving raw pair. -/
def enum (e : Fin (card A) ≃ A) : Fin (card (Pair A)) ≃ Pair A :=
  (finCongr (length e).symm).trans (order e)

def index (e : Fin (card A) ≃ A) (p : Fin (card (Pair A))) : Fin (bound (card A)) :=
  (codes e).get (Fin.cast (length e).symm p)

theorem enum_code (e : Fin (card A) ≃ A) (p : Fin (card (Pair A))) :
    (enum e p).val = raw e (index e p) := rfl

end
end Sudoku.Frontier.Offset.BorderColors

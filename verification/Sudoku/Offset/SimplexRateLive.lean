import Sudoku.Offset.SimplexRateLeaf
import Sudoku.Offset.SimplexCallRootBase
import Sudoku.Offset.SimplexCallLive

/-! Leaf work at the actual band catalogue. Inactive options are frozen.
The bound allows the full search space of assignments to each active band
before checking that its clues, local houses and pins are respected. -/
namespace Sudoku.Frontier.SimplexRate
open Finset SimplexSize SimplexCall SimplexCallRoot SimplexBandCatalog
open SimplexTaperPacket (Word)
open scoped Classical
noncomputable section
variable {C b k : ℕ} {board : Board b} {r u' e m' : Finset (Candidate b)}

theorem band_cap (x : Word (u k)) :
    Fintype.card {i : Fin b // SimplexOffsetDegrees.label (Word (u k)) i = x}
      ≤ b / 2^(u k) + 1 := by
  rw [Fintype.card_subtype]
  simpa only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    using (SimplexOffsetDegrees.band_bounds b x).2

theorem catalog_bound (a : Large C k)
    (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    (W : Finset (Word (u k))) (hw : W.card ≤ 2^(u k-depth k)) :
    Fintype.card ((x : ↥W) → Bundle board r u' e
      (SimplexOffsetDegrees.label (Word (u k))) x.val) ≤ 2^(b^4 / 2^k) :=
  (leaf_size board r u' e _ (b / 2^(u k) + 1) (band_cap (k := k)) W).trans
    (leaf_bits a lo hi hw le_rfl)

theorem live_generic {P : Pool} (W : Finset P.X) (h : ℕ)
    (cap : ∀ x, Fintype.card (P.OptionAt x) ≤ h) :
    (live P W).card ≤ h^W.card := by
  rw [card_live]
  simpa using prod_le_prod (s := W) (fun x _ => cap x)

private theorem card_transfer {A B : Type} {f : Fintype A} {g : Fintype B} {t : ℕ}
    (h : @Fintype.card B g ≤ t) (e : A ≃ B) : @Fintype.card A f ≤ t :=
  (@Fintype.card_congr A B f g e).le.trans h

theorem pool_cap (z : Catalog board r u' e m' (u k)) (x : (pool z).X) :
    Fintype.card ((pool z).OptionAt x) ≤ (b^2)^((b/2^(u k)+1)*b^3) := by
  have h := bundle_size_cap board r u' (e ∩ m') (SimplexOffsetDegrees.label (Word (u k)))
    (b/2^(u k)+1) x (band_cap _)
  refine card_transfer h ?_
  exact Equiv.refl _

theorem live_bound (a : Large C k)
    (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    (z : Catalog board r u' e m' (u k))
    (W : Finset (pool z).X) (hw : W.card ≤ 2^(u k-depth k)) :
    (live (pool z) W).card ≤ 2^(b^4 / 2^k) := by
  refine (live_generic W _ (pool_cap z)).trans ?_
  rw [← pow_mul, Nat.mul_comm ((b/2^(u k)+1)*b^3)]
  exact leaf_bits a lo hi hw le_rfl

theorem live_work (a : Large C k)
    (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    (z : Catalog board r u' e m' (u k))
    (W : Finset (pool z).X) (hw : W.card ≤ 2^(u k-depth k)) :
    (live (pool z) W).card * 2^(b^3) ≤ 2^(baseBits k b) := by
  unfold baseBits
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (live_bound a lo hi z W hw) (Nat.pow_le_pow_right (by decide) (base_arith lo))

theorem active_count {P F I : Type} {v h S J : ℕ} {W : Pool}
    (d : Route W I P F v h S J) : d.active.card = 2^v := by
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective _ d.bij)]
  simp [Word]

theorem route_work (a : Large C k)
    (lo : 16 * u k ≤ b.log2) (hi : b.log2 < 64 * u k)
    (z : Catalog board r u' e m' (u k))
    {P F I : Type} {v h S J : ℕ} (hv : v = u k-depth k)
    (d : Route (pool z) I P F v h S J) :
    (live (pool z) d.active).card * 2^(b^3) ≤ 2^(baseBits k b) :=
  live_work a lo hi z d.active (by rw [active_count,hv])

end
end Sudoku.Frontier.SimplexRate

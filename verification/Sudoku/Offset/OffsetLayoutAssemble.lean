import Sudoku.Offset.OffsetLayoutNumeric
import Sudoku.Offset.OffsetLayoutCoords
import Sudoku.Offset.OffsetLayoutPositions

/-! The greedy placement, the two dummy scans, and the arithmetic decoding
of bin indices give one balanced routing and its executable access tables. -/
namespace Sudoku.Frontier.Offset.Layout
open SimplexOffset SimplexOffsetBits SimplexOffsetBoard SimplexTaperShellPoly
open Finset OffsetPre
open scoped Classical
noncomputable section

variable {ι : Type} {T b p u K D d h S J : ι → ℕ} {x : ι → Bits}

set_option maxHeartbeats 800000 in
theorem assemble
    (hb : Fast T x (fun i => unary (b i)))
    (hp : Fast T x (fun i => unary (p i)))
    (hw : Fast T x (fun i => unary (2^u i)))
    (hK : Fast T x (fun i => unary (K i)))
    (hD : Fast T x (fun i => unary (D i)))
    (hd : Fast T x (fun i => unary (d i)))
    (hl : ∀ i, (x i).length = b i ^ 6)
    (deg : ∀ i r, ((start (b i) (x i)).filter fun a => r ∈ candidateEdge a).card ≤ d i)
    (pos : ∀ i, 0 < d i)
    (fit : ∀ i, 2^u i * K i^2 ≤ b i)
    (room : ∀ i, 8*b i^4 < K i^2 * D i)
    (size : ∀ i, b i^4 + p i = K i^2 * D i)
    (dom : Kernel.Domain T x (fun i => Word (u i) × Key (h i) (S i) (J i)))
    (rep : ∀ i w, dom.rep i w = Kernel.slot w)
    (card : ∀ i, Fintype.card (Word (u i) × Key (h i) (S i) (J i)) = K i) :
    ∃ data : ∀ i, Routing (Rows (b i) (p i)) (Key (h i) (S i) (J i))
      (u i) (K i) (D i) ((d i^2+2)*(D i/2^u i+1)),
      (∀ i, (data i).Prepared (start (b i) (x i))) ∧ Extended T x data := by
  have total (i : ι) : 2^u i ∣ K i^2 * D i := by
    have g := card i
    rw [Fintype.card_prod,word_size] at g
    exact dvd_mul_of_dvd_left (dvd_pow (show 2^u i ∣ K i from ⟨_,g.symm⟩)
      (by decide : 2 ≠ 0)) _
  obtain ⟨e,a,few,count,cap,hr,hp',ha⟩ :=
    numeric hb hp hw hK hD hd hl deg pos fit room size total
  let g := groupEquiv dom card
  let E i := start (b i) (x i)
  have ok (i : ι) := reserve (by positivity : 0 < 2^u i) (fit i) (room i)
  have load (i : ι) := placed (e i) (a i) (g i) (few i) (cap i) (ok i).2.1
  let z i := routed (E i) (e i) (a i) (g i) (load i)
  have eq (i : ι) := (quotaData (total i) (ok i).2.2 (size i)).2.2
  have posns := positions e g hb hp hK hr hp'
  let f := fun i j => cells (e i) (g i) ((idx (b i) (p i)).symm j)
  obtain ⟨coords,words⟩ := coordinates dom card rep
    (fun i j => (f i j).1.1)
    (fun i j => pair (unary (f i j).1.2.val) (unary (f i j).2.val))
    ((hb.pow 4).add hp) posns
  refine ⟨z,?_,⟨⟨ownerFull a hb hw ha,ownersFull a hb hw hl hp ha,posns,words,?_⟩,coords⟩⟩
  · intro i
    exact routing (e i) (a i) (g i) (load i)
      (ownerBalance (a i) _ (count i) (eq i))
  · intro i r
    exact token (idx (b i) (p i)) (owner (b i) (a i)) (sources (E i) (a i))
      (cells (e i) (g i)).toEmbedding (g i).symm.toEmbedding (load i) r

end
end Sudoku.Frontier.Offset.Layout

import Sudoku.Offset.OffsetLayoutFacts
import Sudoku.Offset.OffsetLayoutDummy
import Sudoku.Offset.OffsetLayoutReal
import Sudoku.Offset.OffsetLayoutOwner

/-! Construct the entire balanced numeric layout from a forward mask. The
table of owner incidences, greedy slot assignment, and two dummy scans all
use the same budget and are compiled independently of the board. -/
namespace Sudoku.Frontier.Offset.Layout
open Finset OffsetPre SimplexOffsetBoard
variable {ι : Type} {T b p u K D d : ι → ℕ} {x : ι → Bits}

theorem numeric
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
    (total : ∀ i, 2^u i ∣ K i^2 * D i) :
    ∃ e : ∀ i, (Fin (b i^4) ⊕ Fin (p i)) ≃ Fin (K i^2) × Fin (D i),
    ∃ a : ∀ i, Fin (p i) → Fin (2^u i),
      (∀ i y k, (univ.filter fun t =>
        y ∈ ids (start (b i) (x i)) (u i) t ∧ (e i (.inl t)).1 = k).card ≤
          (d i)^2*(D i/2^u i+1)) ∧
      (∀ i y, (univ.filter fun j => a i j = y).card = quota (b i) ((K i)^2 * D i / 2^u i) y) ∧
      (∀ i y k, (univ.filter fun j => a i j = y ∧ (e i (.inr j)).1 = k).card ≤
        D i / 2^u i + 1 + b i^3) ∧
      Fast T x (fun i => vec (b i^4) (fun j =>
        pair (unary (e i (.inl j)).1.val) (unary (e i (.inl j)).2.val))) ∧
      Fast T x (fun i => vec (p i) (fun j =>
        pair (unary (e i (.inr j)).1.val) (unary (e i (.inr j)).2.val))) ∧
      Fast T x (fun i => vec (p i) (fun j => unary (a i j).val)) := by
  let O := fun i => ids (start (b i) (x i)) (u i)
  have hO : Fast T x (fun i => vec (b i^4) (fun t => vec (2^u i)
      (fun j => [decide (j ∈ O i t)]))) := by
    apply (ownerTable hb hw hl).congr
    intro i
    simp only [O,mem_ids]
  have data (i) := reserve (by positivity : 0 < 2^u i) (fit i) (room i)
  have one := Fast.const hb.1 (unary 1)
  have load := (hd.pow 2).mul ((hD.div hw).add one)
  obtain ⟨f,hload,hf⟩ := real (r := d) (m := fun i => 2*b i^4*d i / 2^u i) O
    (fun i => fewIds _ (deg i)) (fun i => massIds (data i).1 (deg i))
    (fun i => by have := room i; omega)
    (fun i => real_room (by positivity) (room i))
    (fun i => by have := pos i; positivity)
    (fun i => Nat.zero_lt_of_lt (room i)) (hb.pow 4) hw (hK.pow 2) hD load hO
  let U := fun i => K i^2*D i/2^u i
  have hU := ((hK.pow 2).mul hD).div hw
  have q (i) := quotaData (total i) (data i).2.2 (size i)
  have hm := hU.sub (((hb.div hw).add one).mul (hb.pow 3))
  obtain ⟨e,a,eq,ha,hcap,he,ho⟩ := dummy f (fun i => quota (b i) (U i))
    (hb.pow 4) (hK.pow 2) hD hw hm (hb.pow 3) hp hf (quotaTable hb hw hU)
    size (fun _ => by positivity) (fun i => (q i).1) (fun i => (q i).2.1)
  refine ⟨e,a,?_,ha,hcap,?_,he,ho⟩
  · intro i y k
    simp only [eq]
    exact hload i y k
  · exact hf.congr (fun i => by simp only [eq])

end Sudoku.Frontier.Offset.Layout

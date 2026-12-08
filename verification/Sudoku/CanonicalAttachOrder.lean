import Sudoku.CanonicalWeightCounterProgram
import OAI.Algorithms.SubexponentialSAT.Subexp.SelectorProgram

/-!
# Canonical ranks in the descending record pass

The physical attachment loop consumes the last candidate first and prepends
its edge/weight pair. Its two counters give the number of preceding and
following candidates. This file identifies the resulting ascending table
with the existing canonical binary weights at their original global ranks.
-/

namespace Sudoku.CanonicalAttachOrder

open OAI.Algorithms.SubexponentialSAT

/-- The exact order obtained by prepending each processed edge/weight pair. -/
def pairs : List (List Bool) → ℕ → List (List Bool × List Bool)
  | [], _ => []
  | edge :: rest, visited =>
      pairs rest (visited + 1) ++
        [(edge, CanonicalWeightCounterProgram.word rest.length visited)]

@[simp] theorem pairs_nil (visited : ℕ) : pairs [] visited = [] := rfl

theorem pairs_length (edges : List (List Bool)) (visited : ℕ) :
    (pairs edges visited).length = edges.length := by
  induction edges generalizing visited with
  | nil => rfl
  | cons edge rest ih => simp [pairs, ih]

/-- The edge keys regain their original order, independently of their bits. -/
theorem pairs_keys (edges : List (List Bool)) (visited : ℕ) :
    (pairs edges visited).map Prod.fst = edges.reverse := by
  induction edges generalizing visited with
  | nil => rfl
  | cons edge rest ih => simp [pairs, ih, List.reverse_cons]

/-- The additional `visited` parameter records an already processed suffix.
The total high-bit position is `m + visited` throughout the remaining pass. -/
theorem pairs_reverse_ofFn :
    ∀ {m : ℕ} (edge : Fin m → List Bool) (visited : ℕ),
      pairs (List.ofFn edge).reverse visited =
        List.ofFn (fun i : Fin m =>
          (edge i, CanonicalWeightCounterProgram.word i.val (m + visited - i.val - 1))) := by
  intro m
  induction m with
  | zero =>
    intro edge visited
    simp [pairs]
  | succ m ih =>
    intro edge visited
    let edgePrefix : Fin m → List Bool := fun i => edge i.castSucc
    have hrev : (List.ofFn edge).reverse =
        edge (Fin.last m) :: (List.ofFn edgePrefix).reverse := by
      rw [List.ofFn_succ_last]
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rfl
    rw [hrev, pairs, ih edgePrefix (visited + 1)]
    have hlen : (List.ofFn edgePrefix).reverse.length = m := by simp
    rw [hlen]
    conv_rhs => rw [List.ofFn_succ_last]
    apply congrArg₂ List.append
    · apply congrArg List.ofFn
      funext i
      apply Prod.ext
      · rfl
      · apply congrArg (CanonicalWeightCounterProgram.word i.val)
        change m + (visited + 1) - i.val - 1 =
          m + 1 + visited - i.val - 1
        omega
    · apply congrArg (fun p : List Bool × List Bool => [p])
      apply Prod.ext
      · rfl
      · change CanonicalWeightCounterProgram.word m visited =
          CanonicalWeightCounterProgram.word m (m + 1 + visited - m - 1)
        apply congrArg (CanonicalWeightCounterProgram.word m)
        omega

/-- The complete pass attaches exactly the canonical weight of each global
candidate index. There is no rank renumbering of a retained subfamily. -/
theorem pairs_canonical {m : ℕ} (edge : Fin m → List Bool) :
    pairs (List.ofFn edge).reverse 0 =
      List.ofFn (fun i : Fin m => (edge i, CanonicalWeightBits.word i)) := by
  rw [pairs_reverse_ofFn]
  simp only [Nat.add_zero]
  apply congrArg List.ofFn
  funext i
  rw [CanonicalWeightCounterProgram.word_eq i]

/-- A list presentation of the same identity, useful for the board frontend. -/
theorem pairs_canonical_list (edges : List (List Bool)) :
    pairs edges.reverse 0 =
      List.ofFn (fun i : Fin edges.length => (edges[i.val], CanonicalWeightBits.word i)) := by
  simpa only [List.ofFn_getElem] using
    pairs_canonical (fun i : Fin edges.length => edges[i.val])

/-- Decoding the emitted binary payloads gives the already verified objective. -/
theorem canonical_values {m : ℕ} (edge : Fin m → List Bool) :
    (pairs (List.ofFn edge).reverse 0).map
        (fun p => BinaryArithmetic.toNat p.2) =
      List.ofFn (fun i : Fin m => CanonicalWeights.weight i) := by
  rw [pairs_canonical, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact CanonicalWeightBits.word_value i

/-- The exact raw pair wire used by the subset-table selector. -/
theorem rawRecords_cons (edge : List Bool) (rest : List (List Bool)) (visited : ℕ) :
    Subexp.SelectorProgram.rawRecords (pairs (edge :: rest) visited) =
      Subexp.SelectorProgram.rawRecords (pairs rest (visited + 1)) ++
        Encoding.frame edge ++
        Encoding.frame (CanonicalWeightCounterProgram.word rest.length visited) := by
  simp [pairs, Subexp.SelectorProgram.rawRecords, List.flatMap_append, List.append_assoc]

end Sudoku.CanonicalAttachOrder

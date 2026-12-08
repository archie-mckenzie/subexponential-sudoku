import Sudoku.Digits.MaskCNF.Witness

/-! The bounded numerical witnesses enumerate exactly the clauses of the
digit formula after its concrete variable renaming. -/
namespace Sudoku.Frontier.DigitWireMembership

open OAI.Algorithms.SubexponentialSAT
open DigitWireMembershipNumber (index sel state)
open DigitWireMembershipRails (codes codeSet)
open DigitWireMembershipPairs (pairCodes)

private abbrev deg (b : ℕ) (bits : List Bool) (i : Fin (b^4)) := DigitWireDomain.degree b bits i.val
private abbrev rads (k b : ℕ) (bits : List Bool) := Digits.rad k (deg b bits)
private abbrev bad (b : ℕ) (bits : List Bool) (i : Fin (b^4)) (x : Fin (deg b bits i))
    (j : Fin (b^4)) (y : Fin (deg b bits j)) := DigitWireDomain.bad b bits i.val x.val j.val y.val
private abbrev num (k b : ℕ) (bits : List Bool)
    (v : EncodingSize.DigitVar k (rads k b bits)) := (index k (radix k b bits) v).val

private theorem rail_test (k b : ℕ) (bits : List Bool) (P : Finset ℕ → Prop) :
    (∃ C ∈ Digits.rails k (rads k b bits), P (codeSet (num k b bits) C)) ↔
    RailWitness k b bits P := by
  let r := radix k b bits
  have one (i : Fin (b^4)) (g : Fin k) (S : Finset ℕ) :=
    DigitWireMembershipRails.mem_iff (num k b bits)
      (Digits.sel k (rads k b bits) i g) (Digits.state k (rads k b bits) i g)
      (sel k r i.val g.val) (state k r i.val g.val)
      (fun _ => DigitWireMembershipNumber.index_sel ..)
      (fun _ => DigitWireMembershipNumber.index_state ..) S
  constructor
  · rintro ⟨C,hC,hP⟩
    obtain ⟨i,_,G⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨g,_,h⟩ := Finset.mem_biUnion.mp G
    obtain ⟨tag, ht, he⟩ := (one i g _).mp (Finset.mem_image.mpr ⟨C,h,rfl⟩)
    exact ⟨i.val,i.isLt,g.val,g.isLt,tag,ht,he.symm ▸ hP⟩
  · rintro ⟨i,hi,g,hg,tag,ht,hp⟩
    obtain ⟨C,hC,he⟩ := Finset.mem_image.mp ((one ⟨i,hi⟩ ⟨g,hg⟩ _).mpr ⟨tag,ht,rfl⟩)
    refine ⟨C,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_univ _,hC⟩⟩,?_⟩
    rw [he]
    exact hp

private theorem conflict_iff (k b : ℕ) (bits : List Bool)
    (p q : Digits.Entry k (rads k b bits)) :
    Digits.wordConflict k (deg b bits) (bad b bits) p q ↔
    pairConflict b bits p.1.val (finFunctionFinEquiv p.2).val q.1.val (finFunctionFinEquiv q.2).val := by
  change _ ↔ deg b bits p.1 ≤ (finFunctionFinEquiv p.2).val ∨
    deg b bits q.1 ≤ (finFunctionFinEquiv q.2).val ∨ _
  by_cases hp : (finFunctionFinEquiv p.2).val < deg b bits p.1 <;>
    by_cases hq : (finFunctionFinEquiv q.2).val < deg b bits q.1
  · simp only [Digits.wordConflict, Digits.decode, dite_eq_left hp, dite_eq_left hq, bad,
      Nat.not_le_of_lt hp, Nat.not_le_of_lt hq, false_or]
  · simp only [Digits.wordConflict, Digits.decode, dite_eq_left hp, dite_eq_right hq,
      Nat.le_of_not_gt hq, true_or, or_true]
  · simp only [Digits.wordConflict, Digits.decode, dite_eq_right hp, dite_eq_left hq,
      Nat.le_of_not_gt hp, true_or]
  · simp only [Digits.wordConflict, Digits.decode, dite_eq_right hp, dite_eq_right hq,
      Nat.le_of_not_gt hp, true_or]

private theorem pair_test (k b : ℕ) (bits : List Bool) (P : Finset ℕ → Prop) :
    (∃ C ∈ Digits.forbidden k (rads k b bits) (Digits.wordConflict k (deg b bits) (bad b bits)),
      P (codeSet (num k b bits) C)) ↔ PairWitness k b bits P := by
  have image_eq (p q : Digits.Entry k (rads k b bits)) :
      (pairCodes k (radix k b bits) p.1.val (finFunctionFinEquiv p.2).val
        q.1.val (finFunctionFinEquiv q.2).val).toFinset =
        codeSet (num k b bits) (Digits.pairClause k (rads k b bits) p q) :=
    DigitWireMembershipPairs.pairCodes_eq (radix k b bits) p q
  constructor
  · rintro ⟨C,hC,hP⟩
    obtain ⟨⟨p,q⟩,hconf,rfl⟩ := Finset.mem_image.mp hC
    refine ⟨p.1.val,p.1.isLt,(finFunctionFinEquiv p.2).val,(finFunctionFinEquiv p.2).isLt,
      q.1.val,q.1.isLt,(finFunctionFinEquiv q.2).val,(finFunctionFinEquiv q.2).isLt,
      (conflict_iff _ _ _ p q).mp (Finset.mem_filter.mp hconf).2,?_⟩
    rw [image_eq p q]
    exact hP
  · rintro ⟨i,hi,a,ha,j,hj,z,hz,hconf,hP⟩
    let p : Digits.Entry k (rads k b bits) := ⟨⟨i,hi⟩, finFunctionFinEquiv.symm ⟨a,ha⟩⟩
    let q : Digits.Entry k (rads k b bits) := ⟨⟨j,hj⟩, finFunctionFinEquiv.symm ⟨z,hz⟩⟩
    refine ⟨_,Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩,?_⟩
    · apply (conflict_iff _ _ _ p q).mpr
      simpa only [p,q,Equiv.apply_symm_apply] using hconf
    · change P (codeSet (num k b bits) (Digits.pairClause k (rads k b bits) p q))
      rw [←image_eq p q]
      simpa only [p,q,Equiv.apply_symm_apply] using hP

private theorem numbers_rename {V : Type*} [DecidableEq V] {N : ℕ} (ix : V → Fin N)
    (C : SAT.Clause V) :
    (Encoding.clauseNumbers (SparseCoverCNF.renameClause ix C)).toFinset =
      codeSet (fun v => (ix v).val) C := by
  simp only [Encoding.clauseNumbers, Finset.sort_toFinset, SparseCoverCNF.renameClause,
    Finset.image_image]
  rfl

/-- A predicate on the literal-code set of a clause can be evaluated by the
two bounded witness scans, in particular for a target supplied by the serializer. -/
theorem witness_iff (k b : ℕ) (bits : List Bool) (P : Finset ℕ → Prop) :
    RailWitness k b bits P ∨ PairWitness k b bits P ↔
      ∃ C ∈ formula k b bits, P (Encoding.clauseNumbers C).toFinset := by
  rw [←rail_test, ←pair_test]
  let ix : EncodingSize.DigitVar k (rads k b bits) → Fin (varCount k b bits) :=
    index (N := b^4) k (radix k b bits)
  have codes_rename (C : SAT.Clause (EncodingSize.DigitVar k (rads k b bits))) :
      (Encoding.clauseNumbers (SparseCoverCNF.renameClause ix C)).toFinset =
        codeSet (num k b bits) C := numbers_rename ix C
  change _ ↔ ∃ C ∈ SparseCoverCNF.rename ix (Digits.domainFormula k (deg b bits)
    (bad b bits)), P (Encoding.clauseNumbers C).toFinset
  constructor
  · rintro (⟨C,hC,hP⟩ | ⟨C,hC,hP⟩)
    · exact ⟨_, Finset.mem_image.mpr ⟨C, Finset.mem_union_left _ hC, rfl⟩,
        (codes_rename C).symm ▸ hP⟩
    · exact ⟨_, Finset.mem_image.mpr ⟨C, Finset.mem_union_right _ hC, rfl⟩,
        (codes_rename C).symm ▸ hP⟩
  · rintro ⟨D,hD,hP⟩
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hD
    have hp : P (codeSet (num k b bits) C) := (codes_rename C) ▸ hP
    rcases Finset.mem_union.mp hC with h | h
    · exact Or.inl ⟨C,h,hp⟩
    · exact Or.inr ⟨C,h,hp⟩

end Sudoku.Frontier.DigitWireMembership

import Sudoku.SmallCoverDPQueryProgram

/-!
# Uniform bit runtime across all membership queries

Every input field is measured in bits. The bound depends on the number of
static candidates and materialized states, mask width and binary word width;
it is independent of which candidates survive a recovery query.
-/

namespace Sudoku.SmallCoverDPQueryRuntime

open OAI.Algorithms.SubexponentialSAT
open BitProgram
open SmallCoverDPQueryProgram
open SmallCoverDPFamilyBounds (Width)

def statesLengthBound (B K : ℕ) : ℕ := 1 + (2 * K + 2) * B
def familyLengthBound (M K W : ℕ) : ℕ := M * (2 * K + 2 * W + 2)
def finalTableLengthBound (M B K W : ℕ) : ℕ := B * (2 * K + 2 * (W + M) + 2)

/-- A concrete polynomial; neither an arithmetic oracle nor a cost assigned
to a mathematical operation occurs in its execution theorem. -/
def uniformBudget (M B K W : ℕ) : ℕ :=
  (9 * (statesLengthBound B K + K + familyLengthBound M K W + W + W) + 6 * M + 46) +
  (7 * statesLengthBound B K + 9 + B * (25 * K + 15 * W + 46)) +
  SmallCoverDPFamilyRuntime.familyBudget M B K W +
  120 * (finalTableLengthBound M B K W + 1) * (K + (W + M) + W + 1) + 1

/-- A simple polynomial envelope for asymptotic composition. In particular a
subexponential number of materialized states remains subexponential after
all preprocessing bit costs represented by this query program. -/
theorem uniformBudget_le_polynomial (M B K W : ℕ) :
    uniformBudget M B K W ≤ 1000000 * (M + B + K + W + 2) ^ 4 := by
  let T := M + B + K + W + 2
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hM : M ≤ T := by dsimp [T]; omega
  have hB : B ≤ T := by dsimp [T]; omega
  have hB1 : B + 1 ≤ T := by dsimp [T]; omega
  have hKW : K + W + 1 ≤ T := by dsimp [T]; omega
  have hKWM : K + W + M + 2 ≤ T := by dsimp [T]; omega
  have hG : statesLengthBound B K ≤ 3 * T ^ 2 := by
    calc
      _ ≤ 1 + (2 * T) * T := by
        unfold statesLengthBound
        gcongr <;> dsimp [T] <;> omega
      _ ≤ _ := by nlinarith
  have hF : familyLengthBound M K W ≤ 2 * T ^ 2 := by
    calc
      _ ≤ T * (2 * T) := by
        unfold familyLengthBound
        gcongr <;> omega
      _ = _ := by ring
  have hD : finalTableLengthBound M B K W ≤ 2 * T ^ 2 := by
    calc
      _ ≤ T * (2 * T) := by
        unfold finalTableLengthBound
        gcongr <;> omega
      _ = _ := by ring
  have hfield : K + W + W ≤ 2 * T := by omega
  have hcompare : K + (W + M) + W + 1 ≤ 2 * T := by dsimp [T]; omega
  have hinit : 25 * K + 15 * W + 46 ≤ 46 * T := by dsimp [T]; omega
  have hrow : M * (100001 * (B + 1) ^ 2 * (K + W + M + 2)) ≤
      100001 * T ^ 4 := by
    calc
      _ ≤ T * (100001 * T ^ 2 * T) := by gcongr
      _ = _ := by ring
  have hfamily : SmallCoverDPFamilyRuntime.familyBudget M B K W ≤
      14 * T ^ 2 + 8 + 100001 * T ^ 4 := by
    unfold SmallCoverDPFamilyRuntime.familyBudget
    change 7 * familyLengthBound M K W + 8 +
      M * (100001 * (B + 1) ^ 2 * (K + W + M + 2)) ≤ _
    omega
  have hparser :
      9 * (statesLengthBound B K + K + familyLengthBound M K W + W + W) + 6 * M + 46 ≤
        45 * T ^ 2 + 24 * T + 46 := by omega
  have hinit' : 7 * statesLengthBound B K + 9 + B * (25 * K + 15 * W + 46) ≤
      67 * T ^ 2 + 9 := by
    have hmul : B * (25 * K + 15 * W + 46) ≤ T * (46 * T) := Nat.mul_le_mul hB hinit
    nlinarith
  have hread : 120 * (finalTableLengthBound M B K W + 1) * (K + (W + M) + W + 1) ≤
      480 * T ^ 3 + 240 * T := by
    calc
      _ ≤ 120 * (2 * T ^ 2 + 1) * (2 * T) := by gcongr
      _ = _ := by ring
  have h2 : T ≤ T ^ 2 := by nlinarith
  have h3 : T ^ 2 ≤ T ^ 3 := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left T h2
  have h4 : T ^ 3 ≤ T ^ 4 := by
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left T h3
  change uniformBudget M B K W ≤ 1000000 * T ^ 4
  unfold uniformBudget
  nlinarith

theorem initial_width (sentinel : List Bool) (masks : List (List Bool)) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (hs : sentinel.length ≤ W) :
    Width K W (initialTable sentinel masks) := by
  intro pair hp
  obtain ⟨mask, hmask, rfl⟩ := List.mem_map.mp hp
  have hmask' : mask ∈ masks := by simpa using hmask
  exact ⟨hm mask hmask', (SmallCoverDPInitializeProgram.initial_length_le sentinel mask).trans hs⟩

theorem final_width (sentinel : List Bool) (masks : List (List Bool)) (target : List Bool)
    (family : List (List Bool × List Bool)) (selection : List Bool) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K) (hs : sentinel.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    Width K (W + family.length) (finalTable sentinel masks target family selection) :=
  SmallCoverDPFamilyBounds.runTables_width masks target family selection
    (initialTable sentinel masks) K W hm (initial_width sentinel masks K W hm hs) hw

theorem sourceCost_le_uniform (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget bits : List Bool) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hY : target.length ≤ K)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W)
    (hbits : (finalTable sentinel masks target family selection).lookup target = some bits) :
    sourceCost sentinel masks target family selection budget bits K ≤
      uniformBudget family.length masks.length K W := by
  have hG := Encoding.length_encodeList_upper (id : List Bool → List Bool) masks K hm
  have hG' : (Encoding.encodeList id masks).length ≤ statesLengthBound masks.length K := hG
  have hf : ∀ pair ∈ family, pair.1.length ≤ K ∧ pair.2.length ≤ W := by
    intro pair hp
    exact ⟨(hcompatible pair hp).1.le.trans hY, hw pair hp⟩
  have hF : (Subexp.SelectorProgram.rawRecords family).length ≤
      familyLengthBound family.length K W :=
    AssociativeScanBound.rawRecords_length_le K W family hf
  have hinit : Width K W (initialTable sentinel masks) := initial_width sentinel masks K W hm hs
  have hicount : (initialTable sentinel masks).length ≤ masks.length := by simp [initialTable]
  have hfamily := SmallCoverDPFamilyRuntime.sourceBudget_le masks target family selection
    (initialTable sentinel masks) masks.length K W le_rfl hicount hm hinit
    (initial_complete sentinel masks) hcompatible hY hw
  have hfinal := final_width sentinel masks target family selection K W hm hs hw
  have hblen : bits.length ≤ W + family.length :=
    SmallCoverDPRowExecution.lookup_width (finalTable sentinel masks target family selection)
      K (W + family.length) hfinal target bits hbits
  have hcount : (finalTable sentinel masks target family selection).length ≤ masks.length :=
    SmallCoverDPFamilyBounds.runTables_length_le masks target family selection
      (initialTable sentinel masks) hicount
  have hT := AssociativeScanBound.rawRecords_length_le K (W + family.length)
    (finalTable sentinel masks target family selection) hfinal
  have hT' : (Subexp.SelectorProgram.rawRecords
      (finalTable sentinel masks target family selection)).length ≤
        finalTableLengthBound family.length masks.length K W :=
    hT.trans (Nat.mul_le_mul_right _ hcount)
  have hread := SmallCoverDPQueryReadout.decisionCost_le
    (finalTable sentinel masks target family selection) target bits budget
  have hread' : SmallCoverDPQueryReadout.optimumCost
        (finalTable sentinel masks target family selection) target bits +
          20 * (bits.length + budget.length + 1) ≤
      120 * (finalTableLengthBound family.length masks.length K W + 1) *
        (K + (W + family.length) + W + 1) := by
    apply hread.trans
    gcongr
  have hparse : SmallCoverDPQueryEntry.cost (Encoding.encodeList id masks) target
      (Subexp.SelectorProgram.rawRecords family) budget sentinel selection ≤
      9 * (statesLengthBound masks.length K + K +
        familyLengthBound family.length K W + W + W) + 6 * family.length + 46 := by
    unfold SmallCoverDPQueryEntry.cost SmallCoverDPQueryEntry.fieldLength
    rw [hselection]
    omega
  have hi : initializationCost sentinel masks K ≤
      7 * statesLengthBound masks.length K + 9 +
        masks.length * (25 * K + 15 * W + 46) := by
    unfold initializationCost
    gcongr
  unfold sourceCost preparedCost uniformBudget
  omega

/-- All recovery membership words of the required length share this source
bound. The machine and all static fields remain fixed. -/
theorem program_runs_uniform (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    ∃ bits, (finalTable sentinel masks target family selection).lookup target = some bits ∧
      ∃ e : StructuredProgram.State 20 35,
        RunsIn program (uniformBudget family.length masks.length K W)
          (initial program (input sentinel masks target family selection budget)) (e.withPC none) ∧
        e.stacks 0 = bits ∧ e.stacks 1 = [SmallCoverDPQueryReadout.answer bits budget] := by
  obtain ⟨bits, hb, e, he, h0, h1⟩ := program_runs sentinel masks target family selection budget K
    hm hcompatible hselection hTarget
  exact ⟨bits, hb, e, he.mono (sourceCost_le_uniform sentinel masks target family selection budget
    bits K W hm hcompatible hselection (hm target hTarget) hs hbudget hw hb), h0, h1⟩

theorem primitive_query_uniform (sentinel : List Bool) (masks : List (List Bool))
    (target : List Bool) (family : List (List Bool × List Bool))
    (selection budget : List Bool) (K W : ℕ)
    (hm : ∀ mask ∈ masks, mask.length ≤ K)
    (hcompatible : SmallCoverDPFamilyExecution.Compatible masks target family)
    (hselection : selection.length = family.length) (hTarget : target ∈ masks)
    (hs : sentinel.length ≤ W) (hbudget : budget.length ≤ W)
    (hw : ∀ pair ∈ family, pair.2.length ≤ W) :
    ∃ bits, (finalTable sentinel masks target family selection).lookup target = some bits ∧
      (SqrtLogSpace.GuardedCompiler.primitive program).OutputsInTime
        (input sentinel masks target family selection budget)
        (SmallCoverDPQueryReadout.answer bits budget)
        (7 * uniformBudget family.length masks.length K W) := by
  obtain ⟨bits, hb, e, he, h0, h1⟩ := program_runs_uniform sentinel masks target family
    selection budget K W hm hcompatible hselection hTarget hs hbudget hw
  obtain ⟨c, hc, hcstate, hctape⟩ := SqrtLogSpace.GuardedCompiler.primitive_word_execution program
    he rfl h1
  exact ⟨bits, hb, c, hc, by simpa using hcstate⟩

end Sudoku.SmallCoverDPQueryRuntime

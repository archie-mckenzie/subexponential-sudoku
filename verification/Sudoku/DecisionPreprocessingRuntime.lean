import Sudoku.OuterPreprocessingBudget
import Sudoku.ContainerCNFBatchProgram
import Sudoku.PreprocessingPolynomialClosure
import Sudoku.SATBatchUniformRuntime
import Sudoku.BitProgramPipelineRuntime

/-!
Uniform numerical bounds for the concrete query preprocessor, native CNF
serializer and fixed SAT batch. Each component bound is taken from its actual
instruction trace; only the final analytic closure is performed here.
-/

namespace Sudoku.DecisionPreprocessingRuntime

open OAI.Algorithms.SubexponentialSAT
open RecoveryProgramRuntime Filter

def requirementCount (b : ℕ) : ℕ := 4 * b ^ 4
def maskLength (b : ℕ) : ℕ := 1 + (8 * b ^ 4 + 2) * b ^ 6
def weightLength (b : ℕ) : ℕ := (8 * b ^ 4 + 2 * b ^ 6 + 4) * b ^ 6
def inputLength (b : ℕ) : ℕ :=
  2 * (requirementCount b + 1 + maskLength b + weightLength b) + 3 + b ^ 6
def targetBound (b : ℕ) : ℕ := OuterLargeBranchBudget.B (requirementCount b)
def degreeProduct (b : ℕ) : ℕ :=
  ComputableContainerSchedule.fingerprintLimit (requirementCount b) *
    ComputableContainerSchedule.degree (requirementCount b)

def preprocessing (b : ℕ) : ℕ :=
  OuterPreprocessingBudget.budget (b ^ 6) (requirementCount b) (requirementCount b + 1)
    (maskLength b) (weightLength b)

def serialization (b : ℕ) : ℕ :=
  ContainerCNFBatchProgram.instructionBound (requirementCount b) (b ^ 6) (targetBound b + 1)

theorem universe_subexponential : LogSubexponential requirementCount :=
  (LogSubexponential.const 4).mul (LogSubexponential.input.pow 4)

theorem maskLength_subexponential : LogSubexponential maskLength :=
  (LogSubexponential.const 1).add
    (((LogSubexponential.const 8).mul (LogSubexponential.input.pow 4)).add
      (LogSubexponential.const 2) |>.mul (LogSubexponential.input.pow 6))

theorem weightLength_subexponential : LogSubexponential weightLength :=
  ((((LogSubexponential.const 8).mul (LogSubexponential.input.pow 4)).add
    ((LogSubexponential.const 2).mul (LogSubexponential.input.pow 6))).add
      (LogSubexponential.const 4)).mul (LogSubexponential.input.pow 6)

theorem inputLength_subexponential : LogSubexponential inputLength :=
  (((LogSubexponential.const 2).mul
    (((universe_subexponential.add (LogSubexponential.const 1)).add
      maskLength_subexponential).add weightLength_subexponential)).add
      (LogSubexponential.const 3)).add (LogSubexponential.input.pow 6)

theorem targetBound_subexponential : LogSubexponential targetBound := by
  apply PreprocessingPolynomialClosure.base_subexponential.mono
  filter_upwards [PreprocessingBitBudget.universeSize_tendsto.eventually
    ComputableContainerSchedule.eventually_entropy_budget] with b hb
  have htarget : targetBound b ≤ PreprocessingBitBudget.familyBound b := hb.le
  unfold PreprocessingPolynomialClosure.base
  omega

theorem degreeProduct_le (b : ℕ) : degreeProduct b ≤ (requirementCount b + 1) ^ 5 := by
  have hell : ComputableContainerSchedule.fingerprintLimit (requirementCount b) ≤ requirementCount b + 1 :=
    Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hd : ComputableContainerSchedule.degree (requirementCount b) ≤ (requirementCount b + 1) ^ 4 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_self _ _) 1) 4
  calc
    _ ≤ (requirementCount b + 1) * (requirementCount b + 1) ^ 4 := Nat.mul_le_mul hell hd
    _ = _ := by ring

theorem degreeProduct_subexponential : LogSubexponential degreeProduct :=
  ((universe_subexponential.add (LogSubexponential.const 1)).pow 5).mono
    (Eventually.of_forall degreeProduct_le)

theorem preprocessing_subexponential : LogSubexponential preprocessing := by
  have h0 := (LogSubexponential.input.pow 6).add universe_subexponential
  have h1 := h0.add (universe_subexponential.add (LogSubexponential.const 1))
  have h2 := (h1.add maskLength_subexponential).add weightLength_subexponential
  have h3 := (h2.add targetBound_subexponential).add degreeProduct_subexponential
  exact (LogSubexponential.const OuterPreprocessingBudget.coefficient).mul
    ((h3.add (LogSubexponential.const 16)).pow 96)

private theorem compact_subexponential :
    LogSubexponential (fun b => CompactIncidenceProgram.instructionBound (requirementCount b) (b ^ 6)) := by
  apply ((LogSubexponential.const 1000).mul
    (((universe_subexponential.add (LogSubexponential.input.pow 6)).add
      (LogSubexponential.const 1)).pow 3)).mono
  exact Eventually.of_forall (fun b =>
    CompactIncidenceProgram.instructionBound_le (requirementCount b) (b ^ 6))

private theorem rowWire_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.rowWireBound (requirementCount b) (b ^ 6)) := by
  have hU := universe_subexponential
  have hm := LogSubexponential.input.pow 6
  have hc := LogSubexponential.const
  exact (hm.add (hc 2)).add (hU.mul ((hm.mul (hm.add (hc 2))).add (hc 2)))

private theorem rowTime_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.rowTimeBound (requirementCount b) (b ^ 6)) :=
  (LogSubexponential.const 1000).mul
    ((rowWire_subexponential.add (LogSubexponential.const 1)).pow 2)

private theorem clauseWire_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.clauseWireBound (requirementCount b) (b ^ 6)) :=
  rowWire_subexponential.add rowTime_subexponential

private theorem canonicalTime_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.canonicalTimeBound (requirementCount b) (b ^ 6)) :=
  (LogSubexponential.const 6000000).mul
    ((clauseWire_subexponential.add (LogSubexponential.const 1)).pow 5)

private theorem satWord_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.satWordBound (requirementCount b) (b ^ 6)) :=
  clauseWire_subexponential.add canonicalTime_subexponential

theorem leafBudget_subexponential :
    LogSubexponential (fun b => ContainerCNFBatchProgram.leafBudget (requirementCount b) (b ^ 6)) := by
  have hU := universe_subexponential
  have hm := LogSubexponential.input.pow 6
  have hc := LogSubexponential.const
  have hrecords := (hm.mul (((hc 2).mul hU).add (hc 2))).add (hc 1)
  have hstart := (((hc 7).mul hrecords).add ((hc 7).mul hU)).add (hc 10)
  have hnative := hstart.add (compact_subexponential.add (hc 1))
  have hserialized := (hnative.add rowTime_subexponential).add canonicalTime_subexponential
  exact (hserialized.add ((hc 7).mul satWord_subexponential)).add (hc 6)

theorem serialization_subexponential : LogSubexponential serialization :=
  ((targetBound_subexponential.add (LogSubexponential.const 1)).mul
    ((((LogSubexponential.const 6).mul (LogSubexponential.input.pow 6)).add
      (LogSubexponential.const 7)).add leafBudget_subexponential)).add
        (LogSubexponential.const 7)

variable {r s l : ℕ}

noncomputable def runtime (sat : BitProgram.Program r s l) (C A : ℝ) (d b : ℕ) : ℕ :=
  10 * (preprocessing b + serialization b + 1) + 9 * inputLength b + 526 +
    SATBatchUniformRuntime.runtime sat C A d b

theorem runtime_pos (sat : BitProgram.Program r s l) (C A : ℝ) (d b : ℕ) :
    0 < runtime sat C A d b := by unfold runtime; omega

theorem runtime_subexponential (sat : BitProgram.Program r s l)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (d : ℕ) :
    LogSubexponential (runtime sat C A d) := by
  have hsat : LogSubexponential (SATBatchUniformRuntime.runtime sat C A d) :=
    BitProgramPipelineRuntime.logSubexponential_of_log _
      (Eventually.of_forall (SATBatchUniformRuntime.runtime_pos sat C A d))
      (SATBatchUniformRuntime.runtime_subexponential sat C A hC hA d)
  exact ((((LogSubexponential.const 10).mul
    ((preprocessing_subexponential.add serialization_subexponential).add
      (LogSubexponential.const 1))).add
        ((LogSubexponential.const 9).mul inputLength_subexponential)).add
          (LogSubexponential.const 526)).add hsat

end Sudoku.DecisionPreprocessingRuntime

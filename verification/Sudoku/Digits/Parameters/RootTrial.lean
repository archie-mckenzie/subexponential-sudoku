import Sudoku.Digits.Parameters.RootArithmetic
import Sudoku.Digits.Parameters.RootSelect
import Sudoku.Digits.Parameters.RootCost

/-! One iteration of the integer-root search on the actual eight-register
instruction set. All storage outside the root accumulator is restored. -/

namespace Sudoku.Frontier.DigitParamRootTrial

open OAI.Algorithms.SubexponentialSAT BitProgram StructuredCalls
open BinaryArithmetic (toNat)
open DigitParamRootArithmetic (Data result)

abbrev command : Cmd 8 16 := .seq DigitParamRootArithmetic.command DigitParamRootSelect.command

theorem trial_eval (e : ℕ) (d : Data) (h4 : d.stacks 4 = []) (h5 : d.stacks 5 = [])
    (hwork : ∀ i : Fin 16, 8 ≤ i.val → d.stacks i = [])
    (h1 : d.stacks 6 = [true]) (he : d.stacks 7 = e.bits) :
    ∃ t rf word, Eval command t d ⟨rf,Function.update d.stacks 3 word⟩ ∧
      toNat word = (if (toNat (d.stacks 3)+1)^e ≤ toNat (d.stacks 0)
                    then toNat (d.stacks 3)+1 else toNat (d.stacks 3)) ∧
      word.length ≤ (d.stacks 3).length+2 ∧
      t ≤ DigitParamRootCost.coeff e * ((d.stacks 0).length+(d.stacks 3).length+2)^2 := by
  obtain ⟨t,r,u,v,ht,hu,hv,hul,hvl,hcost⟩ :=
    DigitParamRootArithmetic.arithmetic_eval e d h4 h5 hwork h1 he
  let a := result d u v r
  have h0' : a.stacks 0 = d.stacks 0 := by simp [a,result]
  have h3' : a.stacks 3 = d.stacks 3 := by simp [a,result]
  have h4' : a.stacks 4 = u := by simp [a,result]
  have h5' : a.stacks 5 = v := by simp [a,result]
  have h8 : a.stacks 8 = [] := by simp [a,result,hwork 8 (by decide)]
  have h15 : a.stacks 15 = [] := by simp [a,result,hwork 15 (by decide)]
  obtain ⟨s,rf,hs,hsc⟩ := DigitParamRootSelect.select_eval a h8 h15
  let word := DigitParamRootSelect.chosen a
  have hword : word = if (toNat (d.stacks 3)+1)^e ≤ toNat (d.stacks 0) then u else d.stacks 3 := by
    simp only [word,DigitParamRootSelect.chosen,h0',h3',h4',h5',hv,hu]
  have hs' : DigitParamRootSelect.finish a = Function.update d.stacks 3 word := by
    funext i
    by_cases h : i = 3
    · subst i; simp [DigitParamRootSelect.finish,word]
    by_cases h' : i = 4
    · subst i; simp [DigitParamRootSelect.finish,h4]
    by_cases h'' : i = 5
    · subst i; simp [DigitParamRootSelect.finish,h5]
    · simp [a,result,DigitParamRootSelect.finish,h,h',h'']
  rw [hs'] at hs
  refine ⟨t+s,rf,word,ht.seq hs,?_,?_,?_⟩
  · rw [hword]; split <;> simp_all only
  · rw [hword]; split <;> omega
  · rw [h0',h3',h4',h5'] at hsc
    exact (Nat.add_le_add hcost hsc).trans (DigitParamRootCost.bound e
      (d.stacks 3).length (d.stacks 0).length v.length u hul hvl)

end Sudoku.Frontier.DigitParamRootTrial

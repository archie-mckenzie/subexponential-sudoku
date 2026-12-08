import Sudoku.PreprocessingBits
import Sudoku.MinPlusCellProgram
import Sudoku.DPRecordEmitProgram
import Sudoku.AssociativeTableLookup
import OAI.Algorithms.SubexponentialSAT.ExecClauseLookupProgram

/-!
# One physical weighted-cover table update

This file assembles fixed finite programs on 16 Boolean registers and 25
stacks. Every lookup and binary operation executes its instruction table;
the input sizes do not alter the finite control.
-/

namespace Sudoku.SmallCoverDPCellProgram

open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := State 16 25
abbrev Code := Cmd 16 25
abbrev Words := Fin 25 → List Bool

def HighEq (a b : Data) : Prop := ∀ i : Fin 16, 13 ≤ i.val → b.regs i = a.regs i

theorem HighEq.trans {a b c : Data} (hab : HighEq a b) (hbc : HighEq b c) : HighEq a c :=
  fun i hi => (hbc i hi).trans (hab i hi)

def Ready (d : Data) : Prop :=
  ∀ i : Fin 25, i ∉ ([9, 10, 12, 14, 15, 16] : List (Fin 25)) → d.stacks i = []

def reg3 : Fin 3 → Fin 16 := Fin.castAdd 13
def reg5 : Fin 5 → Fin 16 := Fin.castAdd 11
def reg13 : Fin 13 → Fin 16 := Fin.castAdd 3

private theorem embedded_stacks {r s : ℕ} (reg : Fin r → Fin 16)
    (port : Fin s → Fin 25) (hp : Function.Injective port)
    (d : Data) (b : State r s) (target : Words)
    (hin : ∀ i, target (port i) = b.stacks i)
    (hout : ∀ i, (¬ ∃ j, port j = i) → target i = d.stacks i) :
    (embedState reg port d b).stacks = target := by
  funext i
  by_cases hi : ∃ j, port j = i
  · obtain ⟨j, rfl⟩ := hi
    exact (embedState_stack reg port d b hp j).trans (hin j).symm
  · exact (embedState_stack_frame reg port d b i hi).trans (hout i hi).symm

/-- A wrapper around the genuine relocation theorem, retaining a stack-store
equation and the three outer-loop control bits. -/
private theorem lifted_eval {r s l n : ℕ} (p : Program r s l)
    (reg : Fin r → Fin 16) (port : Fin s → Fin 25)
    (hr : Function.Injective reg) (hp : Function.Injective port)
    (hrange : ∀ j, (reg j).val < 13) (d : Data) (a b : State r s)
    (hri : ∀ i, d.regs (reg i) = a.regs i)
    (hsi : ∀ i, d.stacks (port i) = a.stacks i)
    (trace : Trace p n (a.withPC (some p.entry)) (b.withPC none))
    (target : Words) (hin : ∀ i, target (port i) = b.stacks i)
    (hout : ∀ i, (¬ ∃ j, port j = i) → target i = d.stacks i) :
    ∃ e : Data, Eval (.call (ProgramLinking.liftProgram p reg port)) n d e ∧
      e.stacks = target ∧ HighEq d e := by
  have he := eval_call_lifted p reg port d hr hp trace
  have hi : embedState reg port d a = d := by
    apply ExecClauseLookupProgram.embed_eq _ _ hr hp
    · exact hri
    · intro i h; rfl
    · exact hsi
    · intro i h; rfl
  rw [hi] at he
  refine ⟨embedState reg port d b, he,
    embedded_stacks reg port hp d b target hin hout, ?_⟩
  intro i hi
  apply embedState_register_frame
  rintro ⟨j, hj⟩
  have hj' := hrange j
  rw [hj] at hj'
  omega

abbrev copy (src dst : Fin 25) : Code :=
  .call (StackRoutines.copyProgram src dst 24 0 1)

theorem copy_eval (src dst : Fin 25) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 24) (htd : (24 : Fin 25) ≠ dst)
    (htmp : d.stacks 24 = []) :
    ∃ e : Data, Eval (copy src dst) (7 * (d.stacks src).length + 5) d e ∧
      e.stacks = Function.update d.stacks dst (d.stacks src ++ d.stacks dst) ∧
      HighEq d e := by
  let e : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.copyStacks src dst d.stacks⟩
  refine ⟨e, Eval.call _ ?_, rfl, ?_⟩
  · exact ListRegisterProgram.copy_run src dst 24 0 1 hsd hst htd (by decide)
      d.regs d.stacks htmp
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simp [e, readRegs, h0, h1]

abbrev clear (src : Fin 25) : Code := .call (StackRoutines.clearProgram src 0 1)

theorem clear_eval (src : Fin 25) (d : Data) :
    ∃ e : Data, Eval (clear src) (2 * (d.stacks src).length + 3) d e ∧
      e.stacks = Function.update d.stacks src [] ∧ HighEq d e := by
  let e : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks src d.stacks⟩
  refine ⟨e, Eval.call _ ?_, rfl, ?_⟩
  · exact ListRegisterProgram.clear_run src 0 1 d.regs d.stacks
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simp [e, readRegs, h0, h1]

abbrev move (src dst : Fin 25) : Code :=
  .call (StackRoutines.transferProgram src dst 0 1)

theorem move_eval (src dst : Fin 25) (h : src ≠ dst) (d : Data) :
    ∃ e : Data, Eval (move src dst) (3 * (d.stacks src).length + 3) d e ∧
      e.stacks = Function.update (Function.update d.stacks src []) dst
        ((d.stacks src).reverse ++ d.stacks dst) ∧ HighEq d e := by
  let e : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks src dst d.stacks⟩
  refine ⟨e, Eval.call _ ?_, rfl, ?_⟩
  · exact ListRegisterProgram.transfer_run src dst 0 1 h (by decide) d.regs d.stacks
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; simp at hi
    have h1 : i ≠ 1 := by intro h; subst i; simp at hi
    simp [e, readRegs, h0, h1]

def kernelPorts : Fin 9 → Fin 25 := Fin.castAdd 16
abbrev kernel : Code := .call (ProgramLinking.liftProgram
  MinPlusCellProgram.program reg13 kernelPorts)

theorem kernel_eval (d : Data)
    (h3 : d.stacks 3 = []) (h4 : d.stacks 4 = []) (h6 : d.stacks 6 = [])
    (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 101 * ((d.stacks 0).length + (d.stacks 1).length + (d.stacks 2).length + 1),
      ∃ e : Data, Eval kernel n d e ∧
      e.stacks = Function.update (Function.update (Function.update d.stacks
        1 (BinaryArithmetic.add (d.stacks 1) (d.stacks 2))) 2 [])
        3 (MinPlusCellProgram.minBits (d.stacks 0)
          (BinaryArithmetic.add (d.stacks 1) (d.stacks 2))) ∧ HighEq d e := by
  let a : State 13 9 := ⟨d.regs ∘ reg13, d.stacks ∘ kernelPorts⟩
  obtain ⟨n, hn, b, he, hv, hl, hs⟩ := MinPlusCellProgram.minplus_eval_full a
    h3 h4 h6 h7 h8
  have ht : Trace MinPlusCellProgram.program (n + 1)
      (a.withPC (some MinPlusCellProgram.program.entry)) (b.withPC none) := by
    simpa [MinPlusCellProgram.program] using compiled_halt_trace he (0 : Fin 9) 3
  obtain ⟨e, he', hs', hh⟩ := lifted_eval _ reg13 kernelPorts
    (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _)
    (fun j => by change j.val < 13; exact j.isLt) d a b
    (fun _ => rfl) (fun _ => rfl) ht
    (Function.update (Function.update (Function.update d.stacks
      1 (BinaryArithmetic.add (d.stacks 1) (d.stacks 2))) 2 [])
      3 (MinPlusCellProgram.minBits (d.stacks 0)
        (BinaryArithmetic.add (d.stacks 1) (d.stacks 2))))
    (by intro i; rw [hs]; fin_cases i <;> simp [a, kernelPorts])
    (by
      intro i hi
      have h1 : i ≠ 1 := by intro h; exact hi ⟨1, h.symm⟩
      have h2 : i ≠ 2 := by intro h; exact hi ⟨2, h.symm⟩
      have h3 : i ≠ 3 := by intro h; exact hi ⟨3, h.symm⟩
      simp [h1, h2, h3])
  refine ⟨n + 1, ?_, e, he', hs', hh⟩
  change n ≤ 100 * ((d.stacks 0).length + (d.stacks 1).length + (d.stacks 2).length + 1) at hn
  omega

def differencePorts : Fin 3 → Fin 25 := ![17, 13, 24]
abbrev difference : Code := .call (ProgramLinking.liftProgram
  (PreprocessingBits.wordProgram .difference) reg5 differencePorts)

theorem difference_eval (d : Data) (h24 : d.stacks 24 = [])
    (hwidth : (d.stacks 17).length = (d.stacks 13).length) :
    ∃ n ≤ 12 * ((d.stacks 17).length + 1), ∃ e : Data,
      Eval difference n d e ∧
      e.stacks = Function.update (Function.update d.stacks 17
        (List.zipWith (PreprocessingBits.gate .difference) (d.stacks 17) (d.stacks 13))) 13 [] ∧
      HighEq d e := by
  obtain ⟨rf, n, hn, ht⟩ := PreprocessingBits.word_run .difference
    (d.regs ∘ reg5) (d.stacks 17) (d.stacks 13) hwidth
  let a : State 5 3 := ⟨d.regs ∘ reg5,
    PreprocessingBits.stackState (d.stacks 17) (d.stacks 13) []⟩
  let b : State 5 3 := ⟨rf, PreprocessingBits.stackState
    (List.zipWith (PreprocessingBits.gate .difference) (d.stacks 17) (d.stacks 13)) [] []⟩
  have hr : Function.Injective reg5 := Fin.castAdd_injective _ _
  have hp : Function.Injective differencePorts := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [differencePorts]
  have hentry : (PreprocessingBits.wordProgram .difference).entry = 0 := rfl
  have ht' : Trace (PreprocessingBits.wordProgram .difference) n
      (a.withPC (some (PreprocessingBits.wordProgram .difference).entry)) (b.withPC none) := by
    rw [hentry]
    exact ht
  obtain ⟨e, he, hs, hh⟩ := lifted_eval (PreprocessingBits.wordProgram .difference)
    reg5 differencePorts hr hp
    (fun j => by simp [reg5]; omega) d a b (fun _ => rfl)
    (by intro i; fin_cases i <;> simp [a, differencePorts, h24])
    ht'
    (Function.update (Function.update d.stacks 17
      (List.zipWith (PreprocessingBits.gate .difference) (d.stacks 17) (d.stacks 13))) 13 [])
    (by intro i; fin_cases i <;> simp [b, differencePorts, h24])
    (by
      intro i hi
      have h17 : i ≠ 17 := by intro h; exact hi ⟨0, h.symm⟩
      have h13 : i ≠ 13 := by intro h; exact hi ⟨1, h.symm⟩
      simp [h17, h13])
  exact ⟨n, hn, e, he, hs, hh⟩

def associativePorts : Fin 7 → Fin 25 := ![18, 20, 19, 21, 23, 22, 14]
abbrev associativeLookup : Code := .call (ProgramLinking.liftProgram
  AssociativeTableLookup.program reg5 associativePorts)

theorem associativeLookup_eval (d : Data) (table : List (List Bool × List Bool))
    (query bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h19 : d.stacks 19 = query.reverse) (hfound : table.lookup query = some bits)
    (h18 : d.stacks 18 = []) (h20 : d.stacks 20 = []) (h21 : d.stacks 21 = [])
    (h22 : d.stacks 22 = []) (h23 : d.stacks 23 = []) :
    ∃ n ≤ 9 * (Subexp.SelectorProgram.rawRecords table).length +
      Subexp.SelectorProgram.scanBudget query table + 12, ∃ e : Data,
      Eval associativeLookup n d e ∧
      e.stacks = Function.update d.stacks 22 (Encoding.frame bits) ∧ HighEq d e := by
  obtain ⟨n, hn, rf, he, hf⟩ := AssociativeTableLookup.command_eval (d.regs ∘ reg5) query table
  let a := AssociativeTableLookup.data (d.regs ∘ reg5) [] query.reverse []
    (Subexp.SelectorProgram.rawRecords table)
  let b := AssociativeTableLookup.data rf [] query.reverse (Encoding.frame bits)
    (Subexp.SelectorProgram.rawRecords table)
  have ht : Trace AssociativeTableLookup.program (n + 1)
      (a.withPC (some AssociativeTableLookup.program.entry)) (b.withPC none) := by
    simpa [a, b, hfound, Subexp.SelectorProgram.framedResult, AssociativeTableLookup.program] using
      compiled_halt_trace he (6 : Fin 7) 5
  have hp : Function.Injective associativePorts := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [associativePorts]
  obtain ⟨e, he', hs, hh⟩ := lifted_eval _ reg5 associativePorts
    (Fin.castAdd_injective _ _) hp (fun j => by simp [reg5]; omega) d a b
    (fun _ => rfl)
    (by intro i; fin_cases i <;>
      simp [a, AssociativeTableLookup.data, associativePorts, h14, h19, h18, h20, h21, h22, h23]) ht
    (Function.update d.stacks 22 (Encoding.frame bits))
    (by intro i; fin_cases i <;>
      simp [b, AssociativeTableLookup.data, associativePorts, h14, h19, h18, h20, h21, h23])
    (by
      intro i hi
      have h22 : i ≠ 22 := by intro h; exact hi ⟨5, h.symm⟩
      simp [h22])
  exact ⟨n + 1, by omega, e, he', hs, hh⟩

def parsePorts (dst : Fin 25) : Fin 4 → Fin 25 := ![22, dst, 23, 24]
abbrev parse (dst : Fin 25) : Code := .call (ProgramLinking.liftProgram
  DPRecordEmitProgram.parseFrameProgram reg3 (parsePorts dst))

theorem parse_eval (dst : Fin 25) (hdst : dst = 0 ∨ dst = 2)
    (d : Data) (bits : List Bool) (h22 : d.stacks 22 = Encoding.frame bits)
    (hd : d.stacks dst = []) (h24 : d.stacks 24 = []) :
    ∃ e : Data, Eval (parse dst) (9 * bits.length + 8) d e ∧
      e.stacks = Function.update (Function.update d.stacks 22 []) dst bits ∧ HighEq d e := by
  have hp : Function.Injective (parsePorts dst) := by
    rcases hdst with rfl | rfl <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
      simp_all [parsePorts]
  obtain ⟨e, he, hs, hr⟩ := DPRecordEmitProgram.parseFrame_lifted_eval reg3 (parsePorts dst)
    (Fin.castAdd_injective _ _) hp d bits [] (by simpa [parsePorts] using h22) hd h24
  refine ⟨e, he, hs, ?_⟩
  intro i hi
  apply hr
  rintro ⟨j, hj⟩
  have hjv := congrArg Fin.val hj
  have := j.isLt
  simp [reg3] at hjv
  omega

def emitPorts (src : Fin 25) : Fin 4 → Fin 25 := ![23, src, 16, 24]
abbrev emit (src : Fin 25) : Code := .call (ProgramLinking.liftProgram
  DPRecordEmitProgram.emitFrameProgram reg3 (emitPorts src))

theorem emit_eval (src : Fin 25) (hsrc : src = 3 ∨ src = 10)
    (d : Data) (h24 : d.stacks 24 = []) :
    ∃ e : Data, Eval (emit src) (8 * (d.stacks src).length + 12) d e ∧
      e.stacks = Function.update (Function.update d.stacks src []) 16
        (Encoding.frame (d.stacks src) ++ d.stacks 16) ∧ HighEq d e := by
  have hp : Function.Injective (emitPorts src) := by
    rcases hsrc with rfl | rfl <;> intro i j h <;> fin_cases i <;> fin_cases j <;>
      simp_all [emitPorts]
  obtain ⟨e, he, hs, hr⟩ := DPRecordEmitProgram.emitFrame_lifted_eval reg3 (emitPorts src)
    (Fin.castAdd_injective _ _) hp d h24
  refine ⟨e, he, hs, ?_⟩
  intro i hi
  apply hr
  rintro ⟨j, hj⟩
  have hjv := congrArg Fin.val hj
  have := j.isLt
  simp [reg3] at hjv
  omega

abbrev readValue (index dst : Fin 25) : Code :=
  .seq (copy index 18) (.seq (move 18 19)
    (.seq associativeLookup (.seq (parse dst) (clear 19))))

/-- A complete physical associative lookup with query reversal, frame parsing,
and cleanup. The original normal-order query and table are preserved. -/
theorem readValue_eval (index dst : Fin 25)
    (hindex : index = 10 ∨ index = 17) (hdst : dst = 0 ∨ dst = 2)
    (d : Data) (table : List (List Bool × List Bool)) (bits : List Bool)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (hfound : table.lookup (d.stacks index) = some bits)
    (hd : d.stacks dst = [])
    (hempty : ∀ i ∈ ([18,19,20,21,22,23,24] : List (Fin 25)), d.stacks i = []) :
    ∃ n ≤ 9 * (Subexp.SelectorProgram.rawRecords table).length +
      Subexp.SelectorProgram.scanBudget (d.stacks index) table +
      12 * (d.stacks index).length + 9 * bits.length + 31, ∃ e : Data,
      Eval (readValue index dst) n d e ∧
      e.stacks = Function.update d.stacks dst bits ∧ HighEq d e := by
  have h18 := hempty 18 (by simp)
  have h19 := hempty 19 (by simp)
  have h20 := hempty 20 (by simp)
  have h21 := hempty 21 (by simp)
  have h22 := hempty 22 (by simp)
  have h23 := hempty 23 (by simp)
  have h24 := hempty 24 (by simp)
  have hi18 : index ≠ 18 := by rcases hindex with rfl | rfl <;> decide
  have hi24 : index ≠ 24 := by rcases hindex with rfl | rfl <;> decide
  obtain ⟨a, ha, has, har⟩ := copy_eval index 18 d hi18 hi24 (by decide) h24
  have has' : a.stacks = Function.update d.stacks 18 (d.stacks index) := by
    simpa [h18] using has
  obtain ⟨b, hb, hbs, hbr⟩ := move_eval 18 19 (by decide) a
  have hbs' : b.stacks = Function.update d.stacks 19 (d.stacks index).reverse := by
    rw [hbs, has']
    funext i
    fin_cases i <;> simp [h18, h19]
  obtain ⟨n, hn, c, hc, hcs, hcr⟩ := associativeLookup_eval b table (d.stacks index) bits
    (by simpa [hbs'] using h14) (by simp [hbs']) hfound
    (by simpa [hbs'] using h18) (by simpa [hbs'] using h20)
    (by simpa [hbs'] using h21) (by simpa [hbs'] using h22)
    (by simpa [hbs'] using h23)
  have hcd : c.stacks dst = [] := by
    rcases hdst with rfl | rfl <;> simpa [hcs, hbs'] using hd
  obtain ⟨f, hf, hfs, hfr⟩ := parse_eval dst hdst c bits
    (by simp [hcs]) hcd (by simpa [hcs, hbs'] using h24)
  obtain ⟨e, he, hes, her⟩ := clear_eval 19 f
  refine ⟨(7 * (d.stacks index).length + 5) + ((3 * (a.stacks 18).length + 3) +
    (n + ((9 * bits.length + 8) + (2 * (f.stacks 19).length + 3)))), ?_, e,
    ha.seq (hb.seq (hc.seq (hf.seq he))), ?_, har.trans (hbr.trans (hcr.trans (hfr.trans her)))⟩
  · have ha18 : a.stacks 18 = d.stacks index := by simp [has']
    have hf19 : f.stacks 19 = (d.stacks index).reverse := by
      rcases hdst with rfl | rfl <;> simp [hfs, hcs, hbs']
    rw [ha18, hf19, List.length_reverse]
    omega
  · rw [hes, hfs, hcs, hbs']
    funext i
    rcases hdst with rfl | rfl <;> fin_cases i <;> simp [h19, h22]

def differenceWord (mask edge : List Bool) : List Bool :=
  List.zipWith (PreprocessingBits.gate .difference) mask edge

def chosenWord (x weight y : List Bool) : List Bool :=
  MinPlusCellProgram.minBits x (BinaryArithmetic.add weight y)

theorem chosenWord_value (x weight y : List Bool) :
    BinaryArithmetic.toNat (chosenWord x weight y) =
      min (BinaryArithmetic.toNat x)
        (BinaryArithmetic.toNat weight + BinaryArithmetic.toNat y) := by
  unfold chosenWord MinPlusCellProgram.minBits
  split
  · rename_i h
    simp only [BinaryArithmetic.toNat_add] at h
    exact (min_eq_left h.le).symm
  · rename_i h
    simp only [BinaryArithmetic.toNat_add] at h ⊢
    exact (min_eq_right (le_of_not_gt h)).symm

theorem chosenWord_length_le (x weight y : List Bool) :
    (chosenWord x weight y).length ≤
      max x.length (max weight.length y.length + 1) := by
  unfold chosenWord MinPlusCellProgram.minBits
  split
  · exact le_max_left _ _
  · exact (BinaryArithmetic.length_addCarry false weight y).trans (le_max_right _ _)

def result (table : List (List Bool × List Bool)) (edge weight mask : List Bool) : List Bool :=
  chosenWord ((table.lookup mask).getD []) weight
    ((table.lookup (differenceWord mask edge)).getD [])

theorem result_of_lookup (table : List (List Bool × List Bool))
    (edge weight mask x y : List Bool)
    (hx : table.lookup mask = some x) (hy : table.lookup (differenceWord mask edge) = some y) :
    result table edge weight mask = chosenWord x weight y := by
  simp [result, hx, hy]

abbrev command : Code :=
  .seq (copy 10 17) (.seq (copy 12 13) (.seq difference
    (.seq (readValue 10 0) (.seq (readValue 17 2) (.seq (copy 15 1)
      (.seq kernel (.seq (emit 3) (.seq (emit 10)
        (.seq (clear 0) (.seq (clear 1) (clear 17)))))))))))

def cellBudget (table : List (List Bool × List Bool)) (mask edge weight x y : List Bool) : ℕ :=
  18 * (Subexp.SelectorProgram.rawRecords table).length +
    Subexp.SelectorProgram.scanBudget mask table +
    Subexp.SelectorProgram.scanBudget (differenceWord mask edge) table +
    400 * (mask.length + weight.length + x.length + y.length + 1)

/-- Bounded key and binary-value widths turn the measured scan costs into a
uniform polynomial in the number of materialized rows. -/
theorem cellBudget_le (table : List (List Bool × List Bool))
    (mask edge weight x y : List Bool) (K W : ℕ)
    (ht : ∀ p ∈ table, p.1.length ≤ K ∧ p.2.length ≤ W)
    (hm : mask.length ≤ K) (hw : weight.length ≤ W)
    (hx : x.length ≤ W) (hy : y.length ≤ W) :
    cellBudget table mask edge weight x y ≤
      2000 * (table.length + 1) * (K + W + 1) := by
  have hl := AssociativeScanBound.rawRecords_length_le K W table ht
  have hq := AssociativeScanBound.scanBudget_le K W mask table ht
  have hd := AssociativeScanBound.scanBudget_le K W (differenceWord mask edge) table ht
  have hdlen : (differenceWord mask edge).length ≤ K := by
    exact (by simp [differenceWord, List.length_zipWith] :
      (differenceWord mask edge).length ≤ mask.length).trans hm
  have hq' : Subexp.SelectorProgram.scanBudget mask table ≤
      1 + table.length * (26 * K + 13 * W + 40) := hq.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hd' : Subexp.SelectorProgram.scanBudget (differenceWord mask edge) table ≤
      1 + table.length * (26 * K + 13 * W + 40) := hd.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  unfold cellBudget
  nlinarith [Nat.zero_le (table.length * K), Nat.zero_le (table.length * W)]

/-- A full cell transition, including both key comparisons, the incidence-word
difference, binary addition and minimum, record writes, and all cleanup.
Only the current mask is consumed and one key/value pair is prepended. -/
theorem cell_eval (d : Data) (table : List (List Bool × List Bool))
    (mask edge weight x y : List Bool) (hready : Ready d)
    (h10 : d.stacks 10 = mask) (h12 : d.stacks 12 = edge)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h15 : d.stacks 15 = weight) (hwidth : mask.length = edge.length)
    (hx : table.lookup mask = some x)
    (hy : table.lookup (differenceWord mask edge) = some y) :
    ∃ n ≤ cellBudget table mask edge weight x y, ∃ e : Data,
      Eval command n d e ∧
      e.stacks = Function.update (Function.update d.stacks 10 []) 16
        (Encoding.frame mask ++ Encoding.frame (chosenWord x weight y) ++ d.stacks 16) ∧
      HighEq d e := by
  have h0 := hready 0 (by decide)
  have h1 := hready 1 (by decide)
  have h2 := hready 2 (by decide)
  have h3 := hready 3 (by decide)
  have h4 := hready 4 (by decide)
  have h6 := hready 6 (by decide)
  have h7 := hready 7 (by decide)
  have h8 := hready 8 (by decide)
  have h13 := hready 13 (by decide)
  have h17 := hready 17 (by decide)
  have h24 := hready 24 (by decide)
  have haux : ∀ i ∈ ([18,19,20,21,22,23,24] : List (Fin 25)), d.stacks i = [] := by
    intro i hi
    apply hready i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨a, ha, has, har⟩ := copy_eval 10 17 d (by decide) (by decide) (by decide) h24
  have has' : a.stacks = Function.update d.stacks 17 mask := by simpa [h10, h17] using has
  obtain ⟨b, hb, hbs, hbr⟩ := copy_eval 12 13 a (by decide) (by decide) (by decide)
    (by simpa [has'] using h24)
  have hbs' : b.stacks = Function.update (Function.update d.stacks 17 mask) 13 edge := by
    simpa [has', h12, h13] using hbs
  obtain ⟨nd, hnd, c, hc, hcs, hcr⟩ := difference_eval b
    (by simpa [hbs'] using h24) (by simpa [hbs'] using hwidth)
  have hcs' : c.stacks = Function.update d.stacks 17 (differenceWord mask edge) := by
    rw [hcs, hbs']
    funext i
    fin_cases i <;> simp [differenceWord, h13]
  have hdiff : (differenceWord mask edge).length = mask.length := by
    simp [differenceWord, List.length_zipWith, ← hwidth]
  obtain ⟨nx, hnx, q, hq, hqs, hqr⟩ := readValue_eval 10 0 (Or.inl rfl) (Or.inl rfl)
    c table x (by simpa [hcs'] using h14) (by simpa [hcs', h10] using hx)
    (by simpa [hcs'] using h0)
    (by
      intro i hi
      have hh := haux i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [hcs'] using hh)
  have hqs' : q.stacks = Function.update (Function.update d.stacks 17
      (differenceWord mask edge)) 0 x := by simpa [hcs'] using hqs
  obtain ⟨ny, hny, u, hu, hus, hur⟩ := readValue_eval 17 2 (Or.inr rfl) (Or.inr rfl)
    q table y (by simpa [hqs'] using h14) (by simpa [hqs'] using hy)
    (by simpa [hqs'] using h2)
    (by
      intro i hi
      have hh := haux i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [hqs'] using hh)
  have hus' : u.stacks = Function.update (Function.update (Function.update d.stacks 17
      (differenceWord mask edge)) 0 x) 2 y := by simpa [hqs'] using hus
  obtain ⟨v, hv, hvs, hvr⟩ := copy_eval 15 1 u (by decide) (by decide) (by decide)
    (by simpa [hus'] using h24)
  have hvs' : v.stacks = Function.update (Function.update (Function.update
      (Function.update d.stacks 17 (differenceWord mask edge)) 0 x) 2 y) 1 weight := by
    simpa [hus', h15, h1] using hvs
  obtain ⟨nk, hnk, w, hw, hws, hwr⟩ := kernel_eval v
    (by simpa [hvs'] using h3) (by simpa [hvs'] using h4)
    (by simpa [hvs'] using h6) (by simpa [hvs'] using h7) (by simpa [hvs'] using h8)
  have hws' : w.stacks = Function.update (Function.update (Function.update
      (Function.update d.stacks 17 (differenceWord mask edge)) 0 x)
        1 (BinaryArithmetic.add weight y)) 3 (chosenWord x weight y) := by
    rw [hws, hvs']
    funext i
    fin_cases i <;> simp [chosenWord, h2]
  obtain ⟨a₁, ha₁, ha₁s, ha₁r⟩ := emit_eval 3 (Or.inl rfl) w
    (by simpa [hws'] using h24)
  obtain ⟨a₂, ha₂, ha₂s, ha₂r⟩ := emit_eval 10 (Or.inr rfl) a₁
    (by simpa [ha₁s, hws'] using h24)
  obtain ⟨a₃, ha₃, ha₃s, ha₃r⟩ := clear_eval 0 a₂
  obtain ⟨a₄, ha₄, ha₄s, ha₄r⟩ := clear_eval 1 a₃
  obtain ⟨e, he, hes, her⟩ := clear_eval 17 a₄
  have hrun := ha.seq (hb.seq (hc.seq (hq.seq (hu.seq (hv.seq
    (hw.seq (ha₁.seq (ha₂.seq (ha₃.seq (ha₄.seq he))))))))))
  refine ⟨_, ?_, e, hrun, ?_, har.trans (hbr.trans (hcr.trans (hqr.trans
    (hur.trans (hvr.trans (hwr.trans (ha₁r.trans (ha₂r.trans (ha₃r.trans (ha₄r.trans her))))))))))⟩
  · have hsum := BinaryArithmetic.length_addCarry false weight y
    change (BinaryArithmetic.add weight y).length ≤ max weight.length y.length + 1 at hsum
    have hmax : max weight.length y.length ≤ weight.length + y.length :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hchosen : (chosenWord x weight y).length ≤ x.length + weight.length + y.length + 1 := by
      unfold chosenWord MinPlusCellProgram.minBits
      split <;> omega
    simp [hbs'] at hnd
    simp [hcs', h10] at hnx
    simp [hqs'] at hny
    simp [hvs'] at hnk
    simp only [cellBudget]
    simp [has', h12, hus', h15, hws', ha₁s, ha₂s, ha₃s, ha₄s, h10, hdiff]
    omega
  · rw [hes, ha₄s, ha₃s, ha₂s, ha₁s, hws']
    funext i
    fin_cases i <;> simp [h0, h1, h3, h17, h10, List.append_assoc]

def program := compiled command (9 : Fin 25) 16

/-- The complete fixed cell runs on the same primitive tape model as the SAT
machine, with the compiler's fixed seven-transition simulation overhead. -/
theorem cell_primitive (d : Data) (table : List (List Bool × List Bool))
    (mask edge weight x y : List Bool) (hready : Ready d)
    (h10 : d.stacks 10 = mask) (h12 : d.stacks 12 = edge)
    (h14 : d.stacks 14 = Subexp.SelectorProgram.rawRecords table)
    (h15 : d.stacks 15 = weight) (hwidth : mask.length = edge.length)
    (hx : table.lookup mask = some x)
    (hy : table.lookup (differenceWord mask edge) = some y) :
    ∃ e : Data,
      Computation.RunsIn (SqrtLogSpace.GuardedCompiler.primitive program).step
        (7 * (cellBudget table mask edge weight x y + 1))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (d.withPC (some program.entry)))
        (SqrtLogSpace.GuardedCompiler.primitiveCfg program (e.withPC none)) ∧
      e.stacks = Function.update (Function.update d.stacks 10 []) 16
        (Encoding.frame mask ++ Encoding.frame (chosenWord x weight y) ++ d.stacks 16) ∧
      HighEq d e := by
  obtain ⟨n, hn, e, he, hs, hr⟩ := cell_eval d table mask edge weight x y hready
    h10 h12 h14 h15 hwidth hx hy
  refine ⟨e, SqrtLogSpace.GuardedCompiler.primitive_execution program ?_, hs, hr⟩
  refine ⟨n + 1, Nat.add_le_add_right hn 1, ?_⟩
  simpa [program] using compiled_halt_trace he (9 : Fin 25) 16

end Sudoku.SmallCoverDPCellProgram

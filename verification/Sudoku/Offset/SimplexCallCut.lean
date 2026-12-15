import Sudoku.Offset.SimplexCallCutAux

/-! Delete a word coordinate at an interpolation node. Both original
requests and original targets descend through their site labels. -/
namespace Sudoku.Frontier.SimplexCall
open Finset Matrix SimplexTaperPacket
open SimplexBlockSplit (Fiber)
open scoped Classical
noncomputable section

variable {W : Pool} {K I P F : Type} {u h S J : ℕ}

def Route.shade (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) : W.X → Bool :=
  fun x => r.word x i

def Route.cutCol (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) (b : Bool) :
    Fiber (r.shade i ∘ r.site) b ≃ F × Slot u h S J where
  toFun x := ((r.col x.1).1,dropBit i (r.col x.1).2)
  invFun y := ⟨r.col.symm (y.1,ins i b y.2), by
    dsimp only [Function.comp_apply, Route.shade]
    rw [← r.target,r.col.apply_symm_apply]
    exact ins_bit i b y.2⟩
  left_inv x := by
    apply Subtype.ext
    have col : (r.col x.val).2.1 i = b := (congrFun (r.target x.val) i).trans x.property
    change r.col.symm ((r.col x.val).1,ins i b (dropBit i (r.col x.val).2)) = x.val
    have e := ins_dropBit i (r.col x.val).2
    rw [col] at e
    rw [e,Prod.mk.eta,r.col.symm_apply_apply]
  right_inv y := by
    change ((r.col (r.col.symm (y.1,ins i b y.2))).1,
      dropBit i (r.col (r.col.symm (y.1,ins i b y.2))).2) = y
    simp only [r.col.apply_symm_apply, dropBit_ins, Prod.mk.eta]

def Route.cut (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) (b : Bool) :
    Route W (Fiber (r.shade i ∘ r.site) b) P F u h S J where
  active := part r.active (r.shade i) b
  site := r.site ∘ Subtype.val
  mem x := mem_filter.mpr ⟨r.mem x.val,x.property⟩
  word x := r.word x ∘ i.succAbove
  bij := r.dropBij i b
  col := r.cutCol i b
  addr a x := ((r.addr a x.val).1,dropBit i (r.addr a x.val).2)
  owner a x := congrArg (fun t => t ∘ i.succAbove) (r.owner a x.val)
  target x := congrArg (fun t => t ∘ i.succAbove) (r.target x.val)
  read a b x hx := congrArg (fun z => (z.1,dropBit i z.2)) (r.read a b x.val hx)

theorem Route.cut_active (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) (b : Bool) :
    (r.cut i b).active = part r.active (r.shade i) b := rfl

theorem Route.cut_site (r : Route W I P F (u+1) h S J) (i : Fin (u+1)) (b : Bool) :
    (r.cut i b).site = r.site ∘ Subtype.val := rfl

def Data.drop (d : Data K P F (u+1) h) (i : Fin (u+1)) : Data K P F u h where
  U := d.U
  g := d.g ∘ i.succAbove
  a := d.a ∘ i.succAbove
  v t := d.v t ∘ i.succAbove
  w := d.w

variable [CommRing K]

def Data.rest (d : Data K P F (u+1) h) (S J R : ℕ) (i : Fin (u+1)) :=
  merge d.U (fun z => kernelRest S J i d.g d.a (fun j => d.a j - (d.a j)^R) (d.v z) (d.w z))

theorem Route.rest_same (r : Route W I P F (u+1) h S J) (d : Data K P F (u+1) h)
    (R : ℕ) (i : Fin (u+1)) (b : Bool) (a : Pick W)
    (x y : Fiber (r.shade i ∘ r.site) b) :
    d.rest S J R i (r.addr a x.val) (r.col y.val) =
      (d.drop i).mat S J R ((r.cut i b).addr a x) ((r.cut i b).col y) := by
  have same : (r.addr a x.val).2.1 i = (r.col y.val).2.1 i := by
    rw [r.owner,r.target]
    exact x.property.trans y.property.symm
  rw [Data.rest,merge_drop_kernelRest]
  simp only [same,↓reduceIte]
  rfl

theorem Route.rest_cross (r : Route W I P F (u+1) h S J) (d : Data K P F (u+1) h)
    (R : ℕ) (i : Fin (u+1)) (a : Pick W) (x y : I)
    (ne : (r.shade i ∘ r.site) x ≠ (r.shade i ∘ r.site) y) :
    d.rest S J R i (r.addr a x) (r.col y) = 0 := by
  rw [Data.rest,merge_drop_kernelRest,r.owner,r.target]
  split
  next e => exact (ne e).elim
  next => rfl

end
end Sudoku.Frontier.SimplexCall

import Sudoku.Offset.OffsetSeedOrder
import Sudoku.Offset.OffsetModuliGate
import Sudoku.Offset.OffsetSizeBudget
import Sudoku.Offset.OffsetJet
import Sudoku.Offset.OffsetResidueModulus

/-! Realize both initial marker layers uniformly. Every trial number, size
and modulus is extracted from the sparse mask and unary trial input. -/
namespace Sudoku.Frontier.Offset.Seed
open OffsetModuli SimplexSize Polynomial
open SimplexSearch (ready)
open SimplexResidueRootRun (first second)
noncomputable section

abbrev G := Gate ready Size.T
abbrev T (q : Test) := Size.T (side q.1)
abbrev b (q : Test) := side q.1
abbrev k (q : Test) := κ q.1
abbrev n (q : Test) := M 64 (k q) (b q)
abbrev A (q : Test) := first 64 (k q) (b q) + 1
abbrev D (q : Test) := second 64 (k q) (b q) + 1
abbrev R (q : Test) := RingAt q.1 q.2.val

theorem ok (q : Test) : ready (b q) := q.1.val.property.1
theorem cubic : Small T (fun q => 2^((b q)^3)) := Size.small_cubic b

variable (gate : G)
include gate

theorem trial : Fast T input (fun q => unary q.2.val) := (input_fast gate).snd

theorem side_read : Fast T input (fun q => unary (b q)) :=
  (input_fast gate).fst.trans ((side_fast gate).reindex (fun q : Test => q.1))

theorem count : Fast T input (fun q => unary (n q)) := Size.M (side_read gate) ok cubic

theorem fastA : Fast T input (fun q => unary (A q)) :=
  ((count gate).mul (Size.u (side_read gate) ok)).add (Fast.const (side_read gate).1 (unary 1))

theorem fastD : Fast T input (fun q => unary (D q)) :=
  let c m := Fast.const (side_read gate).1 (unary m)
  ((c 2).mul ((count gate).mul ((c 9).mul ((Size.K (side_read gate) ok cubic).pow 2)))).add (c 1)

def field := Scalar.progression (Size.factorial (side_read gate) ok cubic) (trial gate)

def ring : Offset.Scalar T input R :=
  ((field gate).jet (fastD gate)).jet (fastA gate)

theorem rep (q : Test) (v : R q) : (ring gate).rep q v = encode v := rfl

omit gate in
private theorem cut_X {U V : Type} [CommRing U] [CommRing V] (φ : U →+* V) (m : ℕ) :
    SimplexResidueMarkers.cut φ m X = SimplexJets.eps V (m+1) := by
  change SimplexJets.jet _ (0 : V) (Polynomial.map φ X) = _
  rw [map_X,SimplexJets.jet_X,map_zero,add_zero]

theorem outer : (ring gate).Has (fun q => mapAt q.1 q.2.val X) := by
  have h := ((field gate).jet (fastD gate)).eps (fastA gate)
  apply h.congr
  intro q
  exact congrArg ((ring gate).rep q) (cut_X _ _).symm

omit gate in
private theorem cut_CX {U V : Type} [CommRing U] [CommRing V] (φ : U →+* V) (m n : ℕ) :
    SimplexResidueMarkers.cut (SimplexResidueMarkers.cut φ n) m (C X) =
      algebraMap (SimplexJets.Jet V (n+1)) (SimplexJets.Jet (SimplexJets.Jet V (n+1)) (m+1))
        (SimplexJets.eps V (n+1)) := by
  change SimplexJets.jet _ (0 : SimplexJets.Jet V (n+1))
    (Polynomial.map (SimplexResidueMarkers.cut φ n) (C X)) = _
  rw [map_C,SimplexJets.jet_C,cut_X]

theorem inner : (ring gate).Has (fun q => mapAt q.1 q.2.val (C X)) := by
  have h := ((field gate).jet (fastD gate)).lift (fastA gate) ((field gate).eps (fastD gate))
  apply h.congr
  intro q
  exact congrArg ((ring gate).rep q) (cut_CX (Int.castRingHom (ZMod (modulus (u (k q)) q.2.val)))
    (first 64 (k q) (b q)) (second 64 (k q) (b q))).symm

end
end Sudoku.Frontier.Offset.Seed

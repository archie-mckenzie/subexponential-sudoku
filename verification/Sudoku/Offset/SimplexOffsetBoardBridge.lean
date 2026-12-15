import Sudoku.Offset.SimplexOffsetPrepared
import Sudoku.Offset.SimplexOffsetBoard

/-! From any sparse native mask to a balanced rectangular routing and
exact solution recovery by its two marked coefficients. -/
namespace Sudoku.Frontier.SimplexOffset.Routing

open Finset SimplexOffsetBits CauchyJoin ThirdDigitJoin
open scoped Classical

theorem of_board (P : Type) [Fintype P] (A : Type) [Fintype A] [DecidableEq A]
    {b u K B d : ℕ} (C : Finset (Candidate b))
    (deg : ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (hd : 0 < d) (g : Fintype.card (Word u × A) = K)
    (fit : 2^u * K^2 ≤ b) (room : 8*b^4 < K^2*B)
    (size : b^4 + Fintype.card P = K^2 * B) :
    ∃ x : Routing (Cell b ⊕ P) A u K B ((d^2+2)*(B/2^u+1)), x.Prepared C := by
  obtain ⟨owners,owner,f,load,bal,hit,labels⟩ :=
    SimplexOffsetBoard.board P A C deg hd g fit room size
  let code := (Fintype.equivFinOfCardEq g).toEmbedding
  obtain ⟨x,hx,_⟩ := prepare C owners owner f code load bal hit labels
  exact ⟨x,hx⟩

theorem sparse_recovery (P : Type) [Fintype P] [DecidableEq P]
    (A : Type) [Fintype A] [DecidableEq A]
    {b u K B d : ℕ} (C : Finset (Candidate b))
    (deg : ∀ r : Requirement b, (C.filter fun a => r ∈ candidateEdge a).card ≤ d)
    (hd : 0 < d) (g : Fintype.card (Word u × A) = K)
    (fit : 2^u * K^2 ≤ b) (room : 8*b^4 < K^2*B)
    (size : b^4 + Fintype.card P = K^2 * B) :
    ∃ x : Routing (Cell b ⊕ P) A u K B ((d^2+2)*(B/2^u+1)),
      x.Prepared C ∧ ∀ (board : Board b) (R U : Finset (Candidate b)),
        let out := SimplexOffsetRecovery.recover board R U C x.primary x.secondary x.form
        (∀ f, out.1 = some f → Joint board R U f ∧ candidateSet f ⊆ C) ∧
        (out.1.isSome = true ↔ ∃ f, Joint board R U f ∧ candidateSet f ⊆ C) ∧
        out.2 ≤ 1 + b^6 := by
  obtain ⟨x,hx⟩ := of_board P A C deg hd g fit room size
  exact ⟨x,hx,hx.correct⟩

end Sudoku.Frontier.SimplexOffset.Routing

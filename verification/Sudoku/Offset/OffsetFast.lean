import Sudoku.Offset.OffsetBound
namespace Sudoku.Frontier.Offset
open DigitWireLang
namespace Fast
variable {ι κ : Type} {B : ι → ℕ} {x y z : ι → Bits}

theorem length (h : Fast B x y) : Small B (fun i => (y i).length) := by
  obtain ⟨_,_,_,g,e⟩ := h
  exact g.mono (fun i => (e i).length)

theorem reindex (h : Fast B x y) (f : κ → ι) : Fast (B ∘ f) (x ∘ f) (y ∘ f) := by
  obtain ⟨s,p,n,g,e⟩ := h
  exact ⟨s.reindex f,p,n ∘ f,g.reindex f,fun i => e (f i)⟩

theorem trans (h : Fast B x y) (g : Fast B y z) : Fast B x z := by
  obtain ⟨s,p,n,h,u⟩ := h
  obtain ⟨t,q,m,g,v⟩ := g
  exact ⟨s,.comp p q,_,((h.add g).add ((Small.const B 2).mul t)).add (.const B 3),
    fun i => .comp (u i) (v i)⟩

theorem cat (h : Fast B x y) (g : Fast B x z) : Fast B x (fun i => y i ++ z i) := by
  obtain ⟨s,p,n,h,u⟩ := h
  obtain ⟨_,q,m,g,v⟩ := g
  exact ⟨s,.cat p q,_,h.add g,fun i => .cat (u i) (v i)⟩

theorem atom (s : Small B (fun i => (x i).length)) (e : Expr 1) :
    Fast B x (fun i => e.eval (fun _ => x i)) := by
  obtain ⟨C,d,h⟩ := e.budget_poly
  exact ⟨s,.atom e,_,((Small.const B C).mul ((s.add (.const B 1)).pow d)).mono
    (y := fun i => e.budget (x i).length) (fun i => h _),fun i => .atom e _⟩

theorem refl (s : Small B (fun i => (x i).length)) : Fast B x x := atom s (.arg 0)
theorem const (s : Small B (fun i => (x i).length)) (w : Bits) :
    Fast B x (fun _ => w) := atom s (.lit w)
theorem expr (h : Fast B x y) (e : Expr 1) :
    Fast B x (fun i => e.eval (fun _ => y i)) := h.trans (atom h.length e)
theorem congr (h : Fast B x y) (e : ∀ i, y i = z i) : Fast B x z := (funext e : y = z) ▸ h
theorem size (h : Fast B x y) :
    Fast B x (fun i => List.replicate (y i).length true) := h.expr (.size (.arg 0))
theorem tail (h : Fast B x y) :
    Fast B x (fun i => (y i).tail) := h.expr (.drop (.arg 0))
end Fast
end Sudoku.Frontier.Offset

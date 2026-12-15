import Sudoku.Offset.OffsetTowerInterleave

/-! Uniform conversion between a nested vector and a flat vector.
Each loop runs once per level. Its state is exactly one level table. -/
namespace Sudoku.Frontier.Offset.Tower
variable {ι κ : Type} {B : ι → ℕ} {x : ι → Bits} {hs : ι → List ℕ}

structure Plan (B : ι → ℕ) (x : ι → Bits) (hs : ι → List ℕ) : Prop where
  len : Fast B x (fun i => unary (hs i).length)
  tab : Fast B x (fun i => vec (hs i).length (fun a => unary ((hs i).get a)))
  pos : ∀ i h, h ∈ hs i → 0 < h
  sz : Small B (fun i => overhead (hs i))

namespace Plan
variable (p : Plan B x hs)

include p in
theorem pull (g : κ → ι) {y : κ → Bits} (h : Fast (B ∘ g) y (x ∘ g)) :
    Plan (B ∘ g) y (hs ∘ g) :=
  ⟨h.trans (p.len.reindex g), h.trans (p.tab.reindex g),fun j => p.pos (g j),p.sz.reindex g⟩

include p in
theorem total : Fast B x (fun i => unary (hs i).prod) :=
  prod_fast p.len p.tab p.pos (p.sz.mono fun _ => prod_le _)

variable {f : ι → ℕ → Bits}
  (small : Small (fun j : ι × ℕ => B j.1) (fun j => (f j.1 j.2).length))

private abbrev LoopIndex (hs : ι → List ℕ) := Σ i, Fin (hs i).length
private def body (x : ι → Bits) (hs : ι → List ℕ) (f : ι → ℕ → Bits)
    (n : LoopIndex hs → ℕ) (j : LoopIndex hs) :=
  pair (x j.1) (pair (unary j.2.val) (layer (hs j.1) (f j.1) (n j)))

include p small in
private theorem enter (n : LoopIndex hs → ℕ) :
    Fast (fun j : LoopIndex hs => B j.1) (body x hs f n) (body x hs f n) := by
  let π : LoopIndex hs → ι := Sigma.fst
  have q : Small (B ∘ π) (fun j => (unary j.2.val).length) := by
    simp only [unary_length]
    exact (p.len.small.reindex π).mono fun j => j.2.isLt.le
  have state := layer_small (f:=f ∘ π) (hs:=hs ∘ π) (B:=B ∘ π)
    (p.sz.reindex π) (small.reindex (fun j : LoopIndex hs × ℕ => (j.1.1,j.2))) n
  exact Fast.refl ((p.len.1.reindex π).pair (q.pair state))

include p small in
theorem flat_iff :
    Fast B x (fun i => tree (hs i) (f i) 0 1) ↔
      Fast B x (fun i => linear (hs i).prod (f i)) := by
  let π : LoopIndex hs → ι := Sigma.fst
  constructor
  · intro h
    have start : Fast B x (fun i => layer (hs i) (f i) 0) :=
      (h.pair (Fast.const h.1 [])).congr fun _ => (layer_start _ _).symm
    suffices done : Fast B x (fun i => layer (hs i) (f i) (hs i).length) from
      done.congr (fun i => layer_end _ _)
    apply Fast.iter (fun i j => layer (hs i) (f i) j) p.len start
    have u := p.enter small (fun j => j.2.val)
    have p' := p.pull π u.fst
    exact (layer_step (f:=f ∘ π) (fun j : LoopIndex hs => j.2) p'.len p'.tab p'.pos p'.sz
      u.snd.fst).mp u.snd.snd
  · intro h
    let a := fun i j => layer (hs i) (f i) ((hs i).length-j)
    have start : Fast B x (fun i => a i 0) :=
      h.congr fun i => (layer_end _ _).symm
    suffices done : Fast B x (fun i => a i (hs i).length) by
      have out : Fast B x (fun i => pair (tree (hs i) (f i) 0 1) []) :=
        done.congr (fun i => by simp only [a,Nat.sub_self,layer_start])
      exact out.fst
    apply Fast.iter a p.len start
    have u := p.enter small (fun j => (hs j.1).length - j.2.val)
    have p' := p.pull π u.fst
    let n : ∀ j : LoopIndex hs, Fin (hs (π j)).length := fun j =>
      ⟨(hs j.1).length - j.2.val - 1, by dsimp [π]; omega⟩
    have prev := (p'.len.sub u.snd.fst).sub (Fast.const u.1 (unary 1))
    have index := layer_step (f:=f ∘ π) n p'.len p'.tab p'.pos p'.sz prev
    have here : Fast (B ∘ π) (body x hs f (fun j => (hs j.1).length-j.2.val))
        (fun j => layer (hs j.1) (f j.1) ((n j).val+1)) := by
      exact u.snd.snd.congr fun j => congrArg (layer (hs j.1) (f j.1)) (by dsimp [n]; omega)
    exact (index.mpr here).congr fun j => congrArg (layer (hs j.1) (f j.1)) (by dsimp [n]; omega)

end Plan
end Sudoku.Frontier.Offset.Tower

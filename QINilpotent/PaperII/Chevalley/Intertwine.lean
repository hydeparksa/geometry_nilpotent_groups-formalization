module

public import QINilpotent.PaperII.Chevalley.Restrict

/-! An intertwiner for the simple generators intertwines the entire graph, even before it is known to be the graph of a map. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}

variable {U : Type*} [AddCommGroup U] [Module K U]

theorem graph_intertwine (ρ : L →ₗ⁅K⁆ End K U) (F : U →ₗ[K] W)
    (a : ∀ i u, t.X i (F u) = F (ρ (s.X i) u)) (b : ∀ i u, t.Y i (F u) = F (ρ (s.Y i) u))
    {z : L × End K W} (h : z ∈ s.graph t) : ∀ u, z.2 (F u) = F (ρ z.1 u) := by
  refine LieSubalgebra.lieSpan_induction K
    (p := fun v _ => ∀ u, v.2 (F u) = F (ρ v.1 u)) ?_ ?_ ?_ ?_ ?_ h
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact a i
    exact b i
  · intro u
    change 0 = F (ρ 0 u)
    simp
  · intro x y _ _ hx hy u
    change x.2 (F u) + y.2 (F u) = F (ρ (x.1 + y.1) u)
    rw [map_add,LinearMap.add_apply,map_add,hx,hy]
  · intro c x _ hx u
    change c • x.2 (F u) = F (ρ (c • x.1) u)
    rw [map_smul,LinearMap.smul_apply,map_smul,hx]
  · intro x y _ _ hx hy u
    change x.2 (y.2 (F u)) - y.2 (x.2 (F u)) = F (ρ ⁅x.1,y.1⁆ u)
    rw [ρ.map_lie,Ring.lie_def,LinearMap.sub_apply,map_sub,mul_apply_eq_comp,
      mul_apply_eq_comp,hy,hx,hx,hy]

theorem mem_graph (g : s.generated = ⊤) {ρ : L →ₗ⁅K⁆ M} (t : Chevalley K A M)
    (m : s.Matches t ρ) (x : L) : (x,ρ x) ∈ s.graph t := by
  refine s.induction g (fun z => (z,ρ z) ∈ s.graph t) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro i
    rw [m.x]
    exact (s.pair t).X_mem i
  · intro i
    rw [m.y]
    exact (s.pair t).Y_mem i
  · rw [map_zero]; exact (s.graph t).zero_mem
  · intro x y hx hy
    rw [map_add]; exact (s.graph t).add_mem hx hy
  · intro a x hx
    rw [map_smul]; exact (s.graph t).smul_mem _ hx
  · intro x y hx hy
    rw [ρ.map_lie]; exact (s.graph t).lie_mem hx hy

end Chevalley

end QINilpotent.PaperII.Serre

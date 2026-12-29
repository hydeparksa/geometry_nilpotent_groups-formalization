module

public import QINilpotent.PaperII.LightFrame.Commutators

/-! All skews are linear combinations of lowerings, raisings and their mixed commutators, also for a one-dimensional parameter space. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Plane
variable (p : Plane s t i U)

include p
theorem wedge_span {Z : Submodule ℝ (Matrix I I ℝ)}
    (m : height s t i ∈ Z) (l : ∀ u, p.F u ∈ Z) (h : ∀ u, p.R u ∈ Z)
    (b : ∀ u v, s.wedge (p.E u) (p.E v) ∈ Z) : s.skews ≤ Z := by
  have top (a : I → ℝ) : s.wedge a (ray t i 1) ∈ Z := by
    obtain ⟨c,d,u,rfl⟩ := p.full a
    rw [s.add_wedge,s.add_wedge,s.smul_wedge,s.smul_wedge,s.wedge_self,smul_zero,zero_add,
      s.wedge_swap (ray t i 1)]
    exact Z.add_mem (Z.smul_mem d (Z.neg_mem m)) (h _)
  have low (a : I → ℝ) : s.wedge a (ray t i (-1)) ∈ Z := by
    obtain ⟨c,d,u,rfl⟩ := p.full a
    rw [s.add_wedge,s.add_wedge,s.smul_wedge,s.smul_wedge,s.wedge_self,smul_zero,add_zero]
    exact Z.add_mem (Z.smul_mem c m) (l _)
  have mid (a : I → ℝ) (v : U) : s.wedge a (p.E v) ∈ Z := by
    obtain ⟨c,d,u,rfl⟩ := p.full a
    rw [s.add_wedge,s.add_wedge,s.smul_wedge,s.smul_wedge,s.wedge_swap (p.E v),
      s.wedge_swap (p.E v) (ray t i (-1))]
    exact Z.add_mem (Z.add_mem (Z.smul_mem c (Z.neg_mem (h v)))
      (Z.smul_mem d (Z.neg_mem (l v)))) (b u v)
  have all (a w : I → ℝ) : s.wedge a w ∈ Z := by
    obtain ⟨c,d,u,rfl⟩ := p.full w
    rw [s.wedge_add,s.wedge_add,s.wedge_smul,s.wedge_smul]
    exact Z.add_mem (Z.add_mem (Z.smul_mem c (top a)) (Z.smul_mem d (low a))) (mid a u)
  apply s.rot_span
  intro i j
  have g := Z.smul_mem (s.ε j) (all (Pi.single j 1) (Pi.single i 1))
  rwa [s.wedge_unit,smul_smul,s.sq,one_smul] at g

theorem total (Z : Submodule ℝ (Matrix I I ℝ))
    (l : ∀ u, p.F u ∈ Z) (h : ∀ u, p.R u ∈ Z)
    (b : ∀ u v, ⁅p.R u,p.F v⁆ ∈ Z) : s.skews ≤ Z := by
  obtain ⟨w,e⟩ := p.unit
  have m : height s t i ∈ Z := p.unit_pair e ▸ b w w
  refine p.wedge_span m l h ?_
  intro u v
  have q := Z.sub_mem (b v u) (Z.smul_mem ⟪v,u⟫ m)
  rw [p.pair,add_sub_cancel_left] at q
  exact (Z.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp q

end Plane

end QINilpotent.PaperII.LightFrame

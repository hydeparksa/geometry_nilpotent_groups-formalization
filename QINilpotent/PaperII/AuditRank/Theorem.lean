module

public import QINilpotent.PaperII.AuditRank.Test

/-! Paper II §1. The adjoint rank calculation over the complexification uses only Jacobi and the directness of degrees two and three. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Stratification
open Module LieAlgebra Filter Topology VectorField Set Metric
open scoped ContDiff Manifold TensorProduct

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] [FiniteDimensional ℝ E] (h : Stratification I j W c)

attribute [local instance] lie_three
include h

theorem complex_rank (hs : ∀ v, (∀ y ∈ W 1, ⁅j v,y⁆ = 0) → v = 0)
    {x : ℂ ⊗[ℝ] (GroupLieAlgebra I G)} (hx : x ∈ (W 0).baseChange ℂ) (nz : x ≠ 0) :
    2 ≤ finrank ℂ (LinearMap.range (ad ℂ _ x)) := by
  have b (z) (m : z ∈ W 0) (t : ∀ y ∈ W 1, ⁅z,y⁆ = 0) : z = 0 := by
    rw [h.start] at m
    obtain ⟨v,rfl⟩ := m
    rw [hs v t,map_zero]
  have a (z) (m : z ∈ W 0) (t : ∀ y ∈ W 0, ⁅z,y⁆ = 0) : z = 0 := by
    apply b z m
    intro y hy
    rw [h.step] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,w,q,rfl⟩ := hy
      have u : j v ∈ W 0 := h.start.symm ▸ (show j v ∈ j.range from ⟨v,rfl⟩)
      rw [leibniz_lie,t _ u,t _ q,zero_lie,lie_zero,add_zero]
    | zero => rw [lie_zero]
    | smul k y _ p => rw [lie_smul,p,smul_zero]
    | add y z _ _ u v => rw [lie_add,u,v,add_zero]
  exact Rank.two (h.direct.pairwiseDisjoint (show (1:ℕ) ≠ 2 by decide))
    (Rank.detects hx nz a (fun _ m _ t => h.bracket m t))
    (Rank.detects hx nz b (fun _ m _ t => h.bracket m t))

end QINilpotent.PaperII.Audit.Stratification

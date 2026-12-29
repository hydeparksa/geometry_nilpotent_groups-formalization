module

public import QINilpotent.Common.ManifoldLift.Theorem
public import QINilpotent.PaperII.AuditManifold.Second

/-! Paper II, aff:main. The second proof from a stratification of the tangent Lie algebra, with the intrinsic horizontal length distance. -/
@[expose] public section
namespace QINilpotent.PaperII.Main
open Module Set
open scoped ContDiff Manifold
open Audit

variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) G}
    {W : ℕ → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ,E) G)} {c : ℕ}

attribute [local instance] Audit.lie_three

theorem second (h : Stratification 𝓘(ℝ,E) j W c)
    (hs : ∀ x : V, (∀ z ∈ W 1, ⁅j x,z⁆ = 0) → x = 0) :
    Rigid 𝓘(ℝ,E) j W := by
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_lie E G h.nilpotent
  exact h.second e a b hs

end QINilpotent.PaperII.Main

module

public import QINilpotent.Common.ManifoldLift.Chart
public import QINilpotent.Common.ManifoldNilpotent.Theorem

/-! The exponential chart theorem for a simply connected finite-dimensional real Lie group. Either group or Lie algebra nilpotence suffices. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

theorem hausdorff (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] : T2Space G := by
  have := ChartedSpace.t1Space E G
  have := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  exact IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G]

attribute [local instance] Origin.smooth_three

theorem chart_of_unipotent [T2Space G] {o : Origin E G} {n : ℕ} (u : ∀ g, (o.adj g - 1)^n = 0) :
    ∃ e : ExpChart G E, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  obtain ⟨d⟩ := Origin.frame u
  obtain ⟨F₀,a⟩ := d.rays
  exact a.chart d

theorem chart_of_nilpotent [Group.IsNilpotent G] :
    ∃ e : ExpChart G E, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm := by
  have := hausdorff E G
  obtain ⟨o⟩ := origin E G
  exact chart_of_unipotent E G o.unipotent

theorem chart_of_lie (nil : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G)) :
    ∃ e : ExpChart G E, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm := by
  have := hausdorff E G
  obtain ⟨o⟩ := origin E G
  obtain ⟨n,k⟩ := o.lie_unipotent nil
  exact chart_of_unipotent E G k

end QINilpotent.SmoothExp

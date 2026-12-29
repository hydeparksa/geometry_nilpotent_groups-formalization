module

public import QINilpotent.Common.LocalOneParameter.Lines

/-! Continuing a smooth exponential germ by dyadic rescaling. The normalised derivative and local squaring identity suffice for every line to be a one-parameter subgroup. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [IsTopologicalGroup G]

theorem one_parameter (o : Origin E G) {f : E → G}
    (a : o.Based f 0 (ContinuousLinearMap.id ℝ E))
    (reg : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f z)
    (sq : ∀ᶠ z in 𝓝 0, f ((2:ℝ) • z) = f z * f z) :
    ∃ F : E → G, F =ᶠ[𝓝 0] f ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F ∧
      ∀ v : E, ∀ s t : ℝ, F ((s+t) • v) = F (s • v) * F (t • v) := by
  obtain ⟨F,eq,h,t⟩ := Dyadic.extend reg sq
  exact ⟨F,eq,h,(a.congr eq).line t h.continuous⟩

end QINilpotent.SmoothExp

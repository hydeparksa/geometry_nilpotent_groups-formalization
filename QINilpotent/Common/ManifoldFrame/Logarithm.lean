module

public import QINilpotent.Common.ManifoldFrame.Square

/-! A local logarithm with prescribed derivative, obtained by linearising the squaring map. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
variable {x : F} {f h : F → G} {u : F → E}
variable {o : Origin E G}

namespace Frame
variable (d : Frame o)

theorem scales :
    ∀ᶠ z in 𝓝 0, (d.diff o.point (o.square z)).comp (fderiv ℝ o.square z) =
      (2:ℝ) • d.diff o.point z := by
  have t : Tendsto o.square (𝓝 0) (𝓝 0) := by
    simpa [o.square_zero] using o.square_smooth.continuousAt.tendsto
  filter_upwards [o.backward,o.square_germ.eventually_nhds,t.eventually o.backward] with z h r a
  have k := r.self_of_nhds.1.differentiableAt (by simp)
  rw [← d.diff_comp a k,← d.diff_square h]
  exact d.diff_congr (r.mono fun _ v => v.2)

theorem logarithm [FiniteDimensional ℝ E] :
    ∃ L : E → E, L 0 = 0 ∧ HasFDerivAt L (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ᶠ z in 𝓝 0, HasFDerivAt L (d.diff o.point z) z) ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ L z) ∧
      (∀ᶠ z in 𝓝 0, L (o.square z) = (2:ℝ) • L z) :=
  LocalScale.linearise_normalised o.square_zero o.square_smooth o.square_deriv d.diff_point
    (o.backward.mono fun _ a => d.diff_smooth a) d.scales

end Frame

end QINilpotent.SmoothExp

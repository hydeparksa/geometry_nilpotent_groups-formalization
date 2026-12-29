module

public import QINilpotent.Common.ManifoldOrigin.Data

/-! Transport of pointed maps to and from the centred chart. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
variable {x : F} {f h : F → G} {u : F → E}

namespace Origin
variable (o : Origin E G)

theorem at_one : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ o.coord 1 := o.forward.self_of_nhds

theorem at_zero : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ o.point 0 := o.backward.self_of_nhds

theorem tendsto_point : Tendsto o.point (𝓝 0) (𝓝 1) := o.zero ▸ o.at_zero.continuousAt.tendsto

theorem tendsto_coord : Tendsto o.coord (𝓝 1) (𝓝 0) := o.unit ▸ o.at_one.continuousAt.tendsto

theorem smooth_coord (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) (h : f x = 1) :
    ContDiffAt ℝ ∞ (fun z => o.coord (f z)) x :=
  ((show ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ o.coord (f x) by rw [h]; exact o.at_one).comp x a).contDiffAt

omit [NormedSpace ℝ F] in
theorem back (a : ContinuousAt f x) (h : f x = 1) :
    ∀ᶠ z in 𝓝 x, o.point (o.coord (f z)) = f z :=
  (show Tendsto f (𝓝 x) (𝓝 1) by rw [← h]; exact a).eventually o.left

omit [NormedSpace ℝ F] in
theorem front (a : ContinuousAt u x) (h : u x = 0) :
    ∀ᶠ z in 𝓝 x, o.coord (o.point (u z)) = u z :=
  (show Tendsto u (𝓝 x) (𝓝 0) by rw [← h]; exact a).eventually o.right

theorem origin_deriv :
    HasFDerivAt (fun z => o.coord (o.point z)) (ContinuousLinearMap.id ℝ E) 0 :=
  (hasFDerivAt_id _).congr_of_eventuallyEq o.right

end Origin

end QINilpotent.SmoothExp

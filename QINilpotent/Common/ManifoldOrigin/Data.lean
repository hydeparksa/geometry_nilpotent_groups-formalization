module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Centred coordinates on a real Lie group. We use them only on neighbourhoods of the identity and the origin. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric



structure Origin (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] where
  coord : G → E
  point : E → G
  unit : coord 1 = 0
  zero : point 0 = 1
  left : ∀ᶠ g in 𝓝 1, point (coord g) = g
  right : ∀ᶠ x in 𝓝 0, coord (point x) = x
  forward : ∀ᶠ g in 𝓝 1, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ coord g
  backward : ∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ point x

theorem origin (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] :
    Nonempty (Origin E G) := by
  let c := chartAt E (1 : G)
  have m : (1 : G) ∈ c.source := mem_chart_source E 1
  have s := c.open_source.mem_nhds m
  have t := c.open_target.mem_nhds (c.map_source m)
  have add : Tendsto (fun v => v + c 1) (𝓝 0) (𝓝 (c 1)) := by
    simpa using! (continuousAt_id.add (continuousAt_const (y := c 1)) :
      ContinuousAt (fun v => v + c 1) (0:E)).tendsto
  refine ⟨⟨fun g => c g - c 1,fun v => c.symm (v + c 1),sub_self _,?_,?_,?_,?_,?_⟩⟩
  · rw [zero_add,c.left_inv m]
  · filter_upwards [s] with g h
    rw [sub_add_cancel,c.left_inv h]
  · filter_upwards [add t] with v h
    rw [c.right_inv h,add_sub_cancel_right]
  · filter_upwards [s] with g h
    have d : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c g :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds h)
    exact (contDiffAt_id.sub (contDiffAt_const (c := c 1))).contMDiffAt.comp _ d
  filter_upwards [add t] with v h
  have d : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (v + c 1) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds h)
  exact d.comp v (contDiffAt_id.add contDiffAt_const).contMDiffAt

end QINilpotent.SmoothExp

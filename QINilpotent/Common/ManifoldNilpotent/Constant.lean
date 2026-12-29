module

public import QINilpotent.Common.ManifoldNilpotent.Differential
public import Mathlib.Analysis.Calculus.MeanValue

/-! A map whose derivative vanishes in every right translated chart is locally constant. The argument needs no connectedness of a chart domain. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : G → Z}

theorem flat_chart (d : ∀ g, HasFDerivAt (fun x => f (o.point x * g)) (0 : E →L[ℝ] Z) 0)
    (g : G) : ∀ᶠ u in 𝓝 (0:E),
      HasFDerivAt (fun x => f (o.point x * g)) (0 : E →L[ℝ] Z) u := by
  filter_upwards [o.backward] with u a
  let m (x : E) := o.point x * (o.point u)⁻¹
  have sm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ m u := a.mul contMDiffAt_const
  have e : m u = 1 := mul_inv_cancel _
  have md := ((o.smooth_coord sm e).differentiableAt (by simp)).hasFDerivAt
  have b : HasFDerivAt (fun x => f (o.point x * (o.point u*g))) (0 : E →L[ℝ] Z)
      (o.coord (m u)) := by rw [e,o.unit]; exact d _
  have l := b.comp u md
  rw [ContinuousLinearMap.zero_comp] at l
  apply l.congr_of_eventuallyEq
  filter_upwards [o.back sm.continuousAt e] with x k
  simp only [Function.comp_apply,k,m,mul_assoc,inv_mul_cancel_left]

theorem constant (d : ∀ g, HasFDerivAt (fun x => f (o.point x * g)) (0 : E →L[ℝ] Z) 0) :
    IsLocallyConstant f := by
  have := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (o.flat_chart d g)
  let m (x : G) := x * g⁻¹
  have a : Tendsto m (𝓝 g) (𝓝 1) := by
    simpa using! (continuous_id.mul continuous_const : Continuous m).tendsto g
  filter_upwards [a.eventually o.left,(o.tendsto_coord.comp a).eventually
    (ball_mem_nhds _ p)] with x q b
  have eq := (isOpen_ball (x := (0:E)) (ε := r)).is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (f := fun z => f (o.point z * g)) (convex_ball _ _).isPreconnected
    (fun z hz => (k hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (k hz).fderiv) b (mem_ball_self p)
  simpa only [Function.comp_apply,q,m,mul_assoc,inv_mul_cancel,mul_one,o.zero,one_mul] using eq

end QINilpotent.SmoothExp.Origin

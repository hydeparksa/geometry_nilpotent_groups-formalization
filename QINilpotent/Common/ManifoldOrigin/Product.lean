module

public import QINilpotent.Common.ManifoldOrigin.Local

/-! The two identity laws force the derivative of multiplication in any centred chart. -/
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

namespace Origin
variable (o : Origin E G)

noncomputable def prod (z : E × E) := o.coord (o.point z.1 * o.point z.2)

theorem smooth_prod : ContDiffAt ℝ ∞ o.prod 0 := by
  apply o.smooth_coord (f := fun z : E × E => o.point z.1 * o.point z.2)
  · exact (o.at_zero.comp 0 contDiffAt_fst.contMDiffAt).mul
      (o.at_zero.comp 0 contDiffAt_snd.contMDiffAt)
  simp [o.zero]

theorem prod_deriv (u v : E) : fderiv ℝ o.prod 0 (u,v) = u+v := by
  let d := fderiv ℝ o.prod 0
  have hd : HasFDerivAt o.prod d 0 := (o.smooth_prod.differentiableAt (by simp)).hasFDerivAt
  have a (i : E →L[ℝ] E × E) (h : ∀ᶠ z in 𝓝 0, o.prod (i z) = z) (z : E) : d (i z) = z := by
    have e : HasFDerivAt (o.prod ∘ i) (d.comp i) 0 :=
      (show HasFDerivAt o.prod d (i 0) by rw [map_zero]; exact hd).comp 0 i.hasFDerivAt
    have w := e.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h)
    exact DFunLike.congr_fun w z
  have l : d (u,0) = u := a (ContinuousLinearMap.inl ℝ E E)
    (by simpa [prod,o.zero] using o.right) u
  have r : d (0,v) = v := a (ContinuousLinearMap.inr ℝ E E)
    (by simpa [prod,o.zero] using o.right) v
  change d (u,v) = u+v
  rw [show (u,v) = (u,(0:E)) + (0,v) by simp,map_add,l,r]

end Origin

end QINilpotent.SmoothExp

module

public import QINilpotent.Common.ManifoldOrigin.Product

/-! A derivative at a point whose image is the identity. -/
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
variable {A B : F →L[ℝ] E}

namespace Origin
variable (o : Origin E G)

structure Based (f : F → G) (x : F) (A : F →L[ℝ] E) : Prop where
  one : f x = 1
  smooth : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x
  has : HasFDerivAt (fun z => o.coord (f z)) A x

theorem based (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) (h : f x = 1) :
    o.Based f x (fderiv ℝ (fun z => o.coord (f z)) x) :=
  ⟨h,a,((o.smooth_coord a h).differentiableAt (by simp)).hasFDerivAt⟩

theorem point_based : o.Based o.point 0 (ContinuousLinearMap.id ℝ E) :=
  ⟨o.zero,o.at_zero,o.origin_deriv⟩

namespace Based
variable {o : Origin E G}

theorem unique (a : o.Based f x A) (b : o.Based f x B) : A = B := a.has.unique b.has

theorem back (a : o.Based f x A) : ∀ᶠ z in 𝓝 x, o.point (o.coord (f z)) = f z :=
  o.back a.smooth.continuousAt a.one

variable [LieGroup 𝓘(ℝ,E) ∞ G]

theorem mul (a : o.Based f x A) (b : o.Based h x B) :
    o.Based (fun z => f z * h z) x (A+B) := by
  refine ⟨by rw [a.one,b.one,one_mul],a.smooth.mul b.smooth,?_⟩
  have t : HasFDerivAt o.prod (fderiv ℝ o.prod 0) (o.coord (f x),o.coord (h x)) := by
    rw [a.one,b.one,o.unit]
    exact (o.smooth_prod.differentiableAt (by simp)).hasFDerivAt
  have k := t.comp x (a.has.prodMk b.has)
  refine (k.congr_fderiv (g' := A+B) ?_).congr_of_eventuallyEq ?_
  · ext v
    exact o.prod_deriv _ _
  filter_upwards [a.back,b.back] with z u v
  change o.coord (f z * h z) = o.coord (o.point (o.coord (f z)) * o.point (o.coord (h z)))
  rw [u,v]

end Based
end Origin

end QINilpotent.SmoothExp

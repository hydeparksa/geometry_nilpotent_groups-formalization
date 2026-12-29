module

public import QINilpotent.Common.ManifoldOrigin.Nilpotent
public import QINilpotent.Common.SquareLog.Theorem

/-! The differential of a map in left-translation coordinates and its chain rule. -/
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
variable {A B : F →L[ℝ] E}

namespace Origin
variable (o : Origin E G)

noncomputable def vel (f : F → G) (x : F) : F →L[ℝ] E :=
  fderiv ℝ (fun z => o.coord ((f x)⁻¹ * f z)) x

theorem based_vel (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    o.Based (fun z => (f x)⁻¹ * f z) x (o.vel f x) :=
  o.based (contMDiffAt_const.mul a) (inv_mul_cancel _)

theorem Based.vel_eq {o : Origin E G} (a : o.Based f x A) : o.vel f x = A := by
  have b := o.based_vel a.smooth
  rw [a.one,inv_one] at b
  simp only [one_mul] at b
  exact b.unique a

theorem vel_point : o.vel o.point 0 = 1 := o.point_based.vel_eq

theorem vel_comp {p : E → G} (a : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p (u x))
    (d : DifferentiableAt ℝ u x) :
    o.vel (fun z => p (u z)) x = (o.vel p (u x)).comp (fderiv ℝ u x) :=
  ((o.based_vel a).has.comp x d.hasFDerivAt).fderiv

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem vel_congr (e : f =ᶠ[𝓝 x] h) : o.vel f x = o.vel h x := by
  unfold vel
  rw [e.eq_of_nhds]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [e] with z b
  rw [b]

end Origin

end QINilpotent.SmoothExp

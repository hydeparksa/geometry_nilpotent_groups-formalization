module

public import QINilpotent.Common.ManifoldFrame.Data

/-! In centred coordinates the squaring map doubles the frame, including at the origin. -/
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

theorem diff_comp {p : E → G} (a : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p (u x))
    (h : DifferentiableAt ℝ u x) :
    d.diff (fun z => p (u z)) x = (d.diff p (u x)).comp (fderiv ℝ u x) := by
  rw [diff,diff,o.vel_comp a h,ContinuousLinearMap.comp_assoc]

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem diff_congr (e : f =ᶠ[𝓝 x] h) : d.diff f x = d.diff h x := by
  rw [diff,diff,o.vel_congr e,e.eq_of_nhds]

end Frame

namespace Origin
variable (o : Origin E G)

def square (z : E) := o.coord (o.point z * o.point z)

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem square_zero : o.square 0 = 0 := by simp [square,o.zero,o.unit]

theorem square_deriv :
    HasFDerivAt o.square ((2:ℝ) • ContinuousLinearMap.id ℝ E) 0 := by
  rw [two_smul]
  exact (o.point_based.mul o.point_based).has

theorem square_smooth : ContDiffAt ℝ ∞ o.square 0 :=
  o.smooth_coord (o.at_zero.mul o.at_zero) (by simp [o.zero])

theorem square_germ :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ o.square z ∧ o.point (o.square z) = o.point z * o.point z := by
  have t : Tendsto (fun z => o.point z * o.point z) (𝓝 0) (𝓝 1) := by
    simpa [o.zero] using! (o.at_zero.mul o.at_zero).continuousAt.tendsto
  filter_upwards [t.eventually o.forward,t.eventually o.left,o.backward] with z h e a
  exact ⟨(h.comp z (a.mul a)).contDiffAt,e⟩

end Origin

end QINilpotent.SmoothExp

module

public import QINilpotent.Common.ManifoldRays.Local
public import Mathlib.Analysis.Calculus.MeanValue

/-! The derivative of any partial lift of a smooth curve is independent of the inverse branch. -/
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
variable {F₀ : E → G} {y z : E}

namespace Rays
variable (a : Rays o F₀) (d : Frame o)
include a
variable {γ : ℝ → G} {w : ℝ → E} {t : ℝ}

theorem branch_derivative (dw : DifferentiableAt ℝ w t)
    (m : (fun s => F₀ (w s)) =ᶠ[𝓝 t] γ) : HasDerivAt w (d.diff γ t 1) t := by
  have b := d.diff_congr m
  rw [d.diff_comp (a.smooth _) dw,a.uniform] at b
  rw [← b]
  exact dw.hasFDerivAt.hasDerivAt

end Rays

theorem agree_near {w v u : ℝ → E} {t : ℝ} (m : ∀ᶠ s in 𝓝 t, HasDerivAt w (u s) s)
    (n : ∀ᶠ s in 𝓝 t, HasDerivAt v (u s) s) (h : w t = v t) : w =ᶠ[𝓝 t] v := by
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (m.and n)
  have f (s) (a : s ∈ ball t r) : HasDerivAt (w-v) 0 s := by
    have e := (b a : HasDerivAt w (u s) s ∧ HasDerivAt v (u s) s)
    simpa only [sub_self] using e.1.sub e.2
  filter_upwards [ball_mem_nhds t p] with s a
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
    (fun z k => (f z k).differentiableAt.differentiableWithinAt) (fun _ k => (f _ k).deriv)
    a (mem_ball_self p)
  simpa only [Pi.sub_apply,h,sub_self,sub_eq_zero] using eq

end QINilpotent.SmoothExp

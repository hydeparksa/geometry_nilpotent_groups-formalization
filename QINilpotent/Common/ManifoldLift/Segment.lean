module

public import QINilpotent.Common.ManifoldLift.Continue

/-! The corrected velocity of a left translate of a one-parameter subgroup. -/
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

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem velocity (v : E) (t : ℝ) :
    o.vel (fun s : ℝ => F₀ (s • v)) t 1 = v := by
  have e : (fun s : ℝ => o.coord ((F₀ (t • v))⁻¹ * F₀ (s • v))) =
      fun s => o.coord (F₀ ((s-t) • v)) := by
    funext s
    rw [← a.neg,← neg_smul,← a.line,sub_eq_neg_add]
  have h : HasDerivAt (fun s : ℝ => (s-t) • v) v t := by
    simpa using ((hasDerivAt_id' t).sub_const t).smul_const v
  have b : HasFDerivAt (fun x => o.coord (F₀ x)) (ContinuousLinearMap.id ℝ E) ((t-t) • v) := by
    rw [sub_self,zero_smul]
    exact a.init.has
  rw [Origin.vel,e]
  exact (b.comp_hasDerivAt t h).deriv

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem segment (x y : E) (t : ℝ) :
    d.diff (fun s : ℝ => F₀ x * F₀ (s • y)) t 1 = d.mat (F₀ x * F₀ (t • y)) y := by
  rw [Frame.diff,o.vel_left,ContinuousLinearMap.comp_apply,a.velocity]

theorem path (x y : E) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t : ℝ => F₀ x * F₀ (t • y)) :=
  contMDiff_const.mul (a.smooth.comp (contDiff_id.smul contDiff_const).contMDiff)

theorem regular : Continuous (fun z : (E × E) × ℝ =>
    d.mat (F₀ z.1.1 * F₀ (z.2 • z.1.2)) z.1.2) := by
  have h : ContMDiff 𝓘(ℝ,(E × E) × ℝ) 𝓘(ℝ,E) ∞
      (fun z : (E × E) × ℝ => F₀ z.1.1 * F₀ (z.2 • z.1.2)) :=
    (a.smooth.comp (contDiff_fst.comp contDiff_fst).contMDiff).mul
      (a.smooth.comp (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)).contMDiff)
  have f : Continuous (fun z : (E × E) × ℝ => d.mat (F₀ z.1.1 * F₀ (z.2 • z.1.2))) :=
    continuous_iff_continuousAt.mpr fun z => (d.mat_smooth (h z)).continuousAt
  exact f.clm_apply continuous_fst.snd

end Rays

end QINilpotent.SmoothExp

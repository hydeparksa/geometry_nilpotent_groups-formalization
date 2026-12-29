module

public import QINilpotent.PaperII.Mean.Displacement
public import QINilpotent.PaperII.Weak.Jacobian

/-! The two normalised derivatives in red:jets. In exponential
coordinates they are smooth functions of the value and first derivative
of the mean at the origin of space and logarithmic time. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open Profile

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

theorem smooth_at_scale (hf : Continuous F) (hr : 0 < r) :
    smoothMap e (φ.mean H F r) := by
  have sm := (φ.smooth_mean H hf).comp
    ((contDiff_const (c := Real.log r)).prodMk (contDiff_id (E := L)))
  simpa only [smoothMap,smooth,centred,Function.comp_def,Real.exp_log hr,id_eq] using sm

theorem smooth_at_point (hf : Continuous F) (hr : 0 < r) (x : G) :
    ContDiff ℝ ∞ (fun t => e.exp.symm (φ.mean H F (r * Real.exp t) x)) := by
  have sm := (φ.smooth_mean H hf).comp
    (((contDiff_const (c := Real.log r)).add (contDiff_id (E := ℝ))).prodMk
      (contDiff_const (c := e.exp.symm x)))
  simpa only [centred,Function.comp_def,Pi.add_apply,Real.exp_add,Real.exp_log hr,id_eq,
    e.exp.apply_symm_apply] using sm

noncomputable def time (F : G → G) (r : ℝ) (x : G) :=
  deriv (fun t => e.exp.symm ((φ.mean H F r x)⁻¹ * φ.mean H F (r * Real.exp t) x)) 0

theorem time_deriv (hf : Continuous F) (hr : 0 < r) (x : G) :
    HasDerivAt (fun t => e.exp.symm ((φ.mean H F r x)⁻¹ * φ.mean H F (r * Real.exp t) x))
      (φ.time H F r x) 0 := by
  have d := (ExpChart.smooth_relative H.smooth).comp
    ((contDiff_const (c := e.exp.symm (φ.mean H F r x))).prodMk (φ.smooth_at_point H hf hr x))
  simp only [Function.comp_def,Function.uncurry,ExpChart.relative,e.exp.apply_symm_apply] at d
  exact (d.differentiable (by simp) 0).hasDerivAt

noncomputable def spacePart (e : ExpChart G L) (j : Tangent (ℝ × L) L) :=
  (e.dexp j.1).comp (j.2.comp (ContinuousLinearMap.inr ℝ ℝ L))

noncomputable def timePart (e : ExpChart G L) (j : Tangent (ℝ × L) L) :=
  e.dexp j.1 (j.2 (1,0))

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
include H in
theorem smooth_spacePart : ContDiff ℝ ∞ (spacePart e) :=
  ((ExpChart.smooth_dexp H.smooth).comp contDiff_fst).clm_comp
    (contDiff_snd.clm_comp contDiff_const)

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
include H in
theorem smooth_timePart : ContDiff ℝ ∞ (timePart e) :=
  ((ExpChart.smooth_dexp H.smooth).comp contDiff_fst).clm_apply
    (contDiff_snd.clm_apply contDiff_const)

theorem origin_space (hf : Continuous F) :
    jacobian e (φ.mean H F 1) 1 = spacePart e (prolong (φ.centred H F) 0) := by
  let T := ContinuousLinearMap.inr ℝ ℝ L
  have a := (φ.smooth_mean H hf).differentiable (by simp) (T 0)
  have d := a.hasFDerivAt.comp 0 T.hasFDerivAt
  have b : gradient e (e.exp.symm ∘ φ.mean H F 1) 1 =
      (fderiv ℝ (φ.centred H F) 0).comp T := by
    rw [map_zero] at d
    simpa only [gradient,Function.comp_def,T,ContinuousLinearMap.inr_apply,centred,Real.exp_zero,
      one_mul] using! d.fderiv
  rw [(φ.smooth_at_scale H hf zero_lt_one).formula H.smooth,b]
  simp only [spacePart,prolong,centred,Prod.fst_zero,Prod.snd_zero,Real.exp_zero,e.zero]
  rfl

theorem origin_time (hf : Continuous F) :
    φ.time H F 1 1 = timePart e (prolong (φ.centred H F) 0) := by
  have l : HasDerivAt (fun t : ℝ => (t,(0 : L))) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
  have a := (φ.smooth_mean H hf).differentiable (by simp) (0,0)
  have d := ExpChart.dexp_deriv H.smooth (a.hasFDerivAt.comp_hasDerivAt 0 l)
  have h := (φ.time_deriv H hf zero_lt_one 1)
  apply h.unique
  simpa only [timePart,prolong,centred,Function.comp_def,Prod.fst_zero,Prod.snd_zero,e.zero,
    Real.exp_zero,one_mul,ExpChart.relative,e.exp.apply_symm_apply,Prod.mk_zero_zero] using! d

end Mollifier
end QINilpotent.PaperII

module

public import QINilpotent.PaperII.JetComparison.Window

/-! The time component uses the same jet at any centre and scale.
In particular the normalised error is continuous. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

open Profile Mollifier

theorem time_jet (hf : Continuous F) (hr : 0 < r) (x : G) :
    φ.time H F r x = timePart e (prolong (φ.centred H F) (Real.log r,e.exp.symm x)) := by
  let l (t : ℝ) := (Real.log r + t,e.exp.symm x)
  have hl : HasDerivAt l (1,0) 0 :=
    ((hasDerivAt_id' 0).const_add _).prodMk (hasDerivAt_const _ _)
  have a := (φ.smooth_mean H hf).differentiable (by simp) (l 0)
  have d := ExpChart.dexp_deriv H.smooth (a.hasFDerivAt.comp_hasDerivAt 0 hl)
  apply (φ.time_deriv H hf hr x).unique
  simpa only [timePart,prolong,Mollifier.centred,Function.comp_def,l,add_zero,Real.exp_add,
    Real.exp_log hr,ExpChart.relative,e.exp.apply_symm_apply] using! d

theorem smooth_time (hf : Continuous F) :
    ContDiff ℝ ∞ (fun z : ℝ × L => φ.time H F (Real.exp z.1) (e.exp z.2)) := by
  have sm := φ.smooth_mean H hf
  have h : ContDiff ℝ ∞ (prolong (φ.centred H F)) :=
    sm.prodMk (sm.fderiv_right (by simp))
  have eq : (fun z : ℝ × L => φ.time H F (Real.exp z.1) (e.exp z.2)) =
      timePart e ∘ prolong (φ.centred H F) := by
    funext z
    rw [time_jet φ H hf (Real.exp_pos _),Real.log_exp,e.exp.symm_apply_apply]
    rfl
  rw [eq]
  exact (smooth_timePart H).comp h

theorem continuous_normal_time (hf : Continuous F) (hr : 0 < r) :
    Continuous (φ.normalTime H F r) := by
  have ct : Continuous (φ.time H F r) := by
    have h := (smooth_time φ H hf).continuous.comp
      ((continuous_const (y := Real.log r)).prodMk e.exp.symm.continuous)
    simpa only [Function.comp_def,Real.exp_log hr,e.exp.apply_symm_apply] using! h
  have eq : φ.normalTime H F r = (D.linear e r⁻¹) ∘ φ.time H F r := by
    funext x
    rw [Function.comp_apply,← φ.normal_time H hf hr]
    apply e.exp.injective
    rw [D.linear_exp e (inv_pos.mpr hr),D.linear_exp e hr,
      ← H.generates.symm hr,MulEquiv.symm_apply_apply]
  rw [eq]
  exact (D.linear e r⁻¹).continuous.comp ct

noncomputable def normalError (F : G → G) (r : ℝ) (x : G) :=
  max ‖φ.normalSpace H F r x - ContinuousLinearMap.id ℝ L‖ ‖φ.normalTime H F r x‖

theorem normalError_cont (hf : Continuous F) (hr : 0 < r) :
    Continuous (normalError φ H F r) :=
  ((φ.normal_cont H hf hr).sub continuous_const).norm.max (continuous_normal_time φ H hf hr).norm

end QINilpotent.PaperII.Energy

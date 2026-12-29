module

public import QINilpotent.PaperII.Cartan.Family
public import QINilpotent.PaperII.Mean.Normalised

/-! The means form a smooth motion in logarithmic time.
Translation of the time parameter identifies the derivative at an
arbitrary time with that at zero in the centred coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

theorem mean_motion (hf : Continuous F) :
    Motion e (fun s => φ.mean H F (Real.exp s)) (fun s => φ.time H F (Real.exp s)) where
  sm := φ.smooth_mean H hf
  vel s x := by
    have d := φ.time_deriv H hf (Real.exp_pos s) x
    have h : HasDerivAt (fun t => e.exp.symm ((φ.mean H F (Real.exp s) x)⁻¹ *
        φ.mean H F (Real.exp s * Real.exp t) x)) (φ.time H F (Real.exp s) x) (s-s) := by
      rw [sub_self]
      exact d
    have a := h.scomp (h := fun t => t-s) s ((hasDerivAt_id' s).sub_const s)
    simpa only [ExpChart.leftVelocity,Function.comp_def,one_smul,← Real.exp_add,add_sub_cancel]
      using! a

end QINilpotent.PaperII.Cartan

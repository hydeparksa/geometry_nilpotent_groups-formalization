module

public import QINilpotent.PaperII.Paths.Gronwall

/-! Average the differential inequality along a family of segments.
The parameter of a segment is independent of its initial point. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G E : Type*} [MeasurableSpace G] {μ : Measure G}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem average_gronwall [SFinite μ] {w : G → ℝ → E} {u : G → ℝ → ℝ} {A D : ℝ} (ha : 0 ≤ A)
    (lf : ∀ g, LocallyLipschitz (w g))
    (h₀ : Integrable (fun g => ‖w g 0‖^2) μ) (h₁ : Integrable (fun g => ‖w g 1‖^2) μ)
    (hi : Integrable (Function.uncurry u) (μ.prod (volume.restrict (Ioc 0 1))))
    (hn : ∀ g t, 0 ≤ u g t)
    (hu : ∀ t ∈ Ioc (0 : ℝ) 1, (∫ g, u g t ∂μ) ≤ D)
    (hd : ∀ᵐ g ∂μ, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ d : E,
      HasDerivAt (w g) d t ∧ ‖d‖^2 ≤ A * ‖w g t‖^2 + u g t) :
    (∫ g, ‖w g 1‖^2 ∂μ) ≤ Real.exp (A+1) * ((∫ g, ‖w g 0‖^2 ∂μ) + D) := by
  have b : (∫ g, ∫ t in Ioc (0 : ℝ) 1, u g t ∂volume ∂μ) ≤ D := by
    rw [integral_integral_swap hi]
    refine (setIntegral_mono_on hi.integral_prod_right (integrable_const D)
      measurableSet_Ioc hu).trans_eq ?_
    simp [measureReal_def]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right b _) (Real.exp_pos (A+1)).le)
  have int : Integrable (fun g => ∫ t in Ioc (0 : ℝ) 1, u g t) μ := hi.integral_prod_left
  rw [← integral_add h₀ int,← integral_const_mul]
  apply integral_mono_ae h₁ ((h₀.fun_add hi.integral_prod_left).const_mul _)
  filter_upwards [hi.prod_right_ae,hd] with g hg h
  exact line_gronwall (lf g) ha hg (hn g) h

end QINilpotent.PaperII.Energy

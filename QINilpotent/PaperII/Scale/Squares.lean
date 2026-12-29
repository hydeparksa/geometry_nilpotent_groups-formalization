module

public import QINilpotent.PaperII.Scale.FixedWidth

/-! Cauchy–Schwarz in the form needed for the two variations.
All products are integrated on the fixed support ball. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Forms Weak
open Energy
open scoped ContDiff

variable {G : Type*}

section
variable [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] {D : Dilations G}

include D in
theorem square_on_ball {f : G → ℝ} (hf : Continuous f) (s : ℝ) :
    MemLp f 2 (μ.restrict (ball (1 : G) s)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (((hf.pow 2).continuousOn.integrableOn_compact
      (compact_ball_one D s)).mono_set ball_subset_closedBall)

end

variable [MeasurableSpace G] {μ : Measure G}

theorem product_bound {f g : G → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {A B : ℝ} (a : (∫ x, f x^2 ∂μ) ≤ A) (b : (∫ x, g x^2 ∂μ) ≤ B) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
  have ha := (integral_nonneg (μ := μ) (fun x => sq_nonneg (f x))).trans a
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le ((cauchy_sq hf hg).trans
    (mul_le_mul a b (integral_nonneg fun _ => sq_nonneg _) ha))

theorem mixed_bound {f g u : G → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {A B C : ℝ} (a : (∫ x, f x^2 ∂μ) ≤ A) (b : (∫ x, g x^2 ∂μ) ≤ B) (hc : 0 ≤ C)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ C * (g x^2 + f x * g x)) :
    ‖∫ x, u x ∂μ‖ ≤ C * (B + Real.sqrt A * Real.sqrt B) := by
  have i : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  refine (norm_integral_le_of_norm_le ((hg.integrable_sq.add i).const_mul C) hu).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add hg.integrable_sq i]
  exact mul_le_mul_of_nonneg_left (add_le_add b (product_bound hf hg a b)) hc

variable [Group G] [MetricSpace G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

theorem log_nonneg (e : ExpChart G L) (F : G → G) (s : ℝ) : 0 ≤ logMass μ e F s :=
  integral_nonneg fun _ => sq_nonneg _

end QINilpotent.PaperII.Cartan

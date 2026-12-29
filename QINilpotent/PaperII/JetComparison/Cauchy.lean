module

public import QINilpotent.PaperII.Paths.Normalisation

/-! Scalar Cauchy–Schwarz in the form used for the estimates on a
window of integration. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

open scoped RealInnerProductSpace

theorem inner_integral (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

theorem real_square (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_integral]
  simp only [pow_two]

theorem cauchy_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * ∫ x, (g x)^2 ∂μ := by
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)) 2
  rwa [Real.norm_eq_abs,sq_abs,mul_pow,real_square hf,real_square hg,inner_integral] at b

theorem integral_sq (hf : MemLp f 2 μ) [IsFiniteMeasure μ] :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, (f x)^2 ∂μ := by
  simpa only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one] using
    cauchy_sq (memLp_const (1 : ℝ)) hf

theorem window_sq [TopologicalSpace X] [T2Space X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
    {s : Set X} (hs : IsCompact s) (hf : Continuous f) :
    (∫ x in s, f x ∂μ)^2 ≤ μ.real s * ∫ x in s, (f x)^2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := by
    constructor
    simpa using hs.measure_lt_top (μ := μ)
  have m := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact (μ := μ) hs)
  simpa only [measureReal_def,Measure.restrict_apply_univ] using integral_sq m

end QINilpotent.PaperII.Energy

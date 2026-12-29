module

public import QINilpotent.PaperI.MovingBelow.Swap

/-! Dominated convergence through a single compact free test, allowing arbitrary uniformly bounded continuous auxiliary factors. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {X L : Type*} [Group X] [MetricSpace X] [LocallyCompactSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsHaarMeasure ν] [SFinite ν]

theorem peel_limit (ψ : Kernel e) {w g : ℕ → Ω → ℝ} {f : ℕ → X → Ω → ℝ}
    (cw : ∀ i, Continuous (w i)) (cg : ∀ i, Continuous (g i))
    (cf : ∀ i, Continuous (Function.uncurry (f i)))
    {A B : ℝ} {b : X → ℝ} (cb : Continuous b)
    (bw : ∀ i ω, |w i ω| ≤ A) (bg : ∀ i ω, |g i ω| ≤ B)
    (bf : ∀ i y ω, |f i y ω| ≤ b y)
    {a : X → ℝ} (lim : ∀ y, Tendsto (fun i => ∫ ω, w i ω * f i y ω * g i ω ∂μ) atTop (𝓝 (a y))) :
    Tendsto (fun i => ∫ ω, w i ω * (test ν ψ (fun y => f i y ω) * g i ω) ∂μ)
      atTop (𝓝 (test ν ψ a)) := by
  simp_rw [peel μ ν ψ (cw _) (cg _) (cf _)]
  refine test_tendsto ν ψ ?_ ((continuous_const (y := A) |>.mul cb).mul
    (continuous_const (y := B))) ?_ lim
  · intro i
    have hc : Continuous (Function.uncurry (fun y ω => w i ω * f i y ω * g i ω)) :=
      (((cw i).comp continuous_snd).mul (cf i)).mul ((cg i).comp continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  · intro i y
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ,mul_one])
    refine ae_of_all _ fun ω => ?_
    simp only [Real.norm_eq_abs,abs_mul]
    have h₀ := (abs_nonneg _).trans (bw i ω)
    have h₁ := (abs_nonneg _).trans (bf i y ω)
    exact mul_le_mul (mul_le_mul (bw i ω) (bf i y ω) (abs_nonneg _) h₀)
      (bg i ω) (abs_nonneg _) (mul_nonneg h₀ h₁)

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperI.MovingSmooth.Raw

/-! Dominated convergence for a fixed free test and the derivative formula in terms of normalised increments. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {X L : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsHaarMeasure μ]

theorem test_tendsto (χ : Kernel e) {f : ℕ → X → ℝ} {a b : X → ℝ}
    (c : ∀ i, Continuous (f i)) (cb : Continuous b)
    (bound : ∀ i x, |f i x| ≤ b x)
    (lim : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (a x))) :
    Tendsto (fun i => test μ χ (f i)) atTop (𝓝 (test μ χ a)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun i => ((test_cont χ).mul (c i)).aestronglyMeasurable)
    (test_integrable μ χ cb).norm (fun i => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (lim x).const_mul _)
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((bound i x).trans (le_abs_self _)) (abs_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [IsInvInvariant ν] [IsMulRightInvariant ν]

theorem grad_increment (φ : Kernel W.e) (u : V) {r : ℝ} (hr : 0 < r)
    {f : W.G → ℝ} (hf : Continuous f) (x : W.G) :
    grad W ν φ r u f x =
      test ν (cut W u φ) (fun y => r⁻¹ * (f (x * W.D.δ r y) - f x)) := by
  have hc : Continuous (fun y => f (x * W.D.δ r y)) :=
    hf.comp (continuous_const.mul (W.D.continuous hr))
  rw [test_mul,test_sub ν _ hc continuous_const,test_const,cut_zero,zero_mul,sub_zero]
  rfl

omit [MeasurableSpace W.G] [BorelSpace W.G] in
theorem normal_increment {K : ℝ≥0} {f : W.G → ℝ} (hf : LipschitzWith K f) {r : ℝ} (hr : 0 < r)
    (x y : W.G) :
    |r⁻¹ * (f (x * W.D.δ r y) - f x)| ≤ K * dist 1 y := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,div_le_iff₀ hr]
  exact scale_increment W hf hr x y

end QINilpotent.PaperI.Moving

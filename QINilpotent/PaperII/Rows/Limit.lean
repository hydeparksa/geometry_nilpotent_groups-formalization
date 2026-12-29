module

public import QINilpotent.PaperII.Rows.Grad

/-! The one-derivative limit on bounded measurable tests of
compact support. It will be used with the other rows held fixed. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {q : ℕ → E → ℝ} {p : E → ℝ} {v : E}

omit [FiniteDimensional ℝ E] in
theorem derivative_bound (hp : LipschitzWith k p) (v : E) :
    Bounded (fun x => fderiv ℝ p x v) := by
  refine ⟨((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp
    (measurable_fderiv ℝ p),k * ‖v‖,fun x => ?_⟩
  exact ((fderiv ℝ p x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hp) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
theorem test_distance (hp : LipschitzWith k p) (ha : Integrable a μ) (hb : Integrable b μ)
    (v : E) : dist (∫ x, fderiv ℝ p x v * a x ∂μ) (∫ x, fderiv ℝ p x v * b x ∂μ) ≤
      ((k:ℝ) * ‖v‖ + 1) * ∫ x, ‖a x - b x‖ ∂μ := by
  have h := derivative_bound hp v
  rw [dist_eq_norm,← integral_sub (h.mul_int ha) (h.mul_int hb),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ha.sub hb).norm.const_mul _) ?_
  filter_upwards with x
  rw [← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact ((fderiv ℝ p x).le_opNorm v).trans ((mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ hp) (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))

theorem grad_limit (hq : ∀ n, LipschitzWith k (q n)) (hp : LipschitzWith k p)
    (lim : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x)))
    (ha : Bounded a) (hs : HasCompactSupport a) (v : E) :
    Tendsto (fun n => ∫ x, fderiv ℝ (q n) x v * a x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ p x v * a x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let K := (k:ℝ) * ‖v‖ + 1
  have kn : 0 < K := by unfold K; positivity
  obtain ⟨b,hb,cb,ib⟩ := ha.approx hs μ (div_pos (div_pos he (by norm_num : (0:ℝ) < 3)) kn)
  have bd (g : E → ℝ) (hg : LipschitzWith k g) :
      dist (∫ x, fderiv ℝ g x v * a x ∂μ) (∫ x, fderiv ℝ g x v * b x ∂μ) < ε / 3 :=
    (test_distance hg (ha.integrable hs) (hb.continuous.integrable_of_hasCompactSupport cb)
      v).trans_lt ((lt_div_iff₀' kn).mp ib)
  filter_upwards [Metric.tendsto_nhds.mp (test_limit (μ := μ) hq hp lim hb cb v)
    (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, fderiv ℝ (q n) x v * b x ∂μ) _) ?_
  have t := dist_triangle (∫ x, fderiv ℝ (q n) x v * b x ∂μ)
    (∫ x, fderiv ℝ p x v * b x ∂μ) (∫ x, fderiv ℝ p x v * a x ∂μ)
  have j := bd p hp
  rw [dist_comm] at j
  linarith [bd _ (hq n)]

end QINilpotent.PaperII.Leaf

module

public import QINilpotent.PaperII.Leaf.Average

/-! Simultaneous approximation of a Lipschitz map and its
derivative, with the original bound everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f g : E → W} {k l : ℝ≥0}
    {x : E} {φ : ContDiffBump (0 : E)}
open ContinuousLinearMap
open scoped Convolution

omit [FiniteDimensional ℝ W] in
theorem avg_bound {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    ‖avg μ φ f x‖ ≤ M := by
  let p := φ.normed μ
  have t : Integrable (fun y => p y * M) μ := φ.integrable_normed.mul_const _
  change ‖∫ y, p y • f (x-y) ∂μ‖ ≤ M
  refine (norm_integral_le_of_norm_le t ?_).trans ?_
  · filter_upwards with y
    have n : 0 ≤ p y := φ.nonneg_normed y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg n]
    exact mul_le_mul_of_nonneg_left (h _) n
  rw [integral_mul_const,show ∫ y, p y ∂μ = 1 from φ.integral_normed,one_mul]

theorem local_diff (hf : LipschitzWith k f) : LocallyIntegrable (fderiv ℝ f) μ := by
  apply (continuous_const (y := (k:ℝ))).locallyIntegrable.mono
    (measurable_fderiv ℝ f).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg k.coe_nonneg]
  exact norm_fderiv_le_of_lipschitz ℝ hf

noncomputable def bump (E : Type*) [NormedAddCommGroup E] (n : ℕ) :
    ContDiffBump (0 : E) :=
  ⟨(1 / (n+1 : ℝ))/2,1 / (n+1 : ℝ),by positivity,half_lt_self (by positivity)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shrink : Tendsto (fun n => (bump E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def smoothen (μ : Measure E) [IsAddHaarMeasure μ] (f : E → W) (n : ℕ) :=
  avg μ (bump E n) f

theorem smoothen_limit (hf : Continuous f) (x : E) :
    Tendsto (fun n => smoothen μ f n x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous shrink hf x

theorem smoothen_diff (hf : LipschitzWith k f) :
    ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (smoothen μ f n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  simp_rw [smoothen,avg_diff hf]
  have r : ∀ᶠ n in atTop, (bump E n).rOut ≤ 2 * (bump E n).rIn := by
    filter_upwards with n
    exact (mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)).symm.le
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable shrink r (local_diff hf)

theorem smoothen_bound (hf : LipschitzWith k f) (n : ℕ) (x : E) :
    ‖fderiv ℝ (smoothen μ f n) x‖ ≤ k := by
  rw [smoothen,avg_diff hf]
  exact avg_bound fun _ => norm_fderiv_le_of_lipschitz ℝ hf

end QINilpotent.PaperII.Leaf

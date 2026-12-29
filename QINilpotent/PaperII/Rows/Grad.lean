module

public import QINilpotent.PaperII.Rows.Approx

/-! Single derivatives of an equi-Lipschitz sequence converge
on compactly supported smooth tests by integration by parts. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {q : ℕ → E → ℝ} {p : E → ℝ} {v : E}

theorem parts (hp : LipschitzWith k p) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (v : E) : (∫ x, fderiv ℝ p x v * χ x ∂μ) = ∫ x, fderiv ℝ χ x (-v) * p x ∂μ := by
  obtain ⟨_,l⟩ := compact_lip (hc.of_le (by simp)).locallyLipschitz hs
  refine Eq.trans (integral_congr_ae ?_) ((hp.integral_lineDeriv_mul_eq l hs v).trans
    (integral_congr_ae ?_))
  · filter_upwards [hp.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  filter_upwards with x
  rw [(hc.differentiable (by simp) x).lineDeriv_eq_fderiv]

theorem test_limit (hq : ∀ n, LipschitzWith k (q n)) (hp : LipschitzWith k p)
    (lim : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (p x)))
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (v : E) :
    Tendsto (fun n => ∫ x, fderiv ℝ (q n) x v * χ x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ p x v * χ x ∂μ)) := by
  simp_rw [parts (hq _) hc hs,parts hp hc hs]
  let d (x : E) := fderiv ℝ χ x (-v)
  have c : Continuous d := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have t : HasCompactSupport d :=
    hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ..)
  obtain ⟨R,b⟩ := (lim 0).norm.bddAbove_range
  have bd (n : ℕ) (x : E) : ‖q n x‖ ≤ (k:ℝ) * dist x 0 + R := by
    rw [← dist_zero_right]
    refine (dist_triangle _ (q n 0) 0).trans (add_le_add ((hq n).dist_le_mul _ _) ?_)
    rw [dist_zero_right]
    exact b (mem_range_self n)
  refine tendsto_integral_of_dominated_convergence (fun x => ‖d x‖ * ((k:ℝ) * dist x 0 + R))
    (fun n => (c.mul (hq n).continuous).aestronglyMeasurable) ?_ ?_ ?_
  · exact (c.norm.mul ((continuous_const.mul
      (continuous_id.dist continuous_const)).add continuous_const)).integrable_of_hasCompactSupport
      t.norm.mul_right
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bd n x) (norm_nonneg _)
  filter_upwards with x using tendsto_const_nhds.mul (lim x)

end QINilpotent.PaperII.Leaf

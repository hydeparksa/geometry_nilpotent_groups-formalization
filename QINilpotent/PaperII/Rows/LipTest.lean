module

public import QINilpotent.PaperII.Rows.Field

/-! Extend the divergence identity to compactly supported
Lipschitz tests. All smoothed tests have a common compact support. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}

open scoped Pointwise

theorem smoothen_support (hs : HasCompactSupport χ) (n : ℕ) :
    tsupport (smoothen μ χ n) ⊆ tsupport χ + closedBall (0:E) 1 := by
  apply closure_minimal _ (IsCompact.add hs (isCompact_closedBall _ _)).isClosed
  refine (support_convolution_subset_swap _).trans (add_subset_add subset_closure ?_)
  rw [ContDiffBump.support_normed_eq]
  refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
  change (1:ℝ) / (n+1 : ℝ) ≤ 1
  exact one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ n+1 by simp)
    |>.trans (by norm_num)

theorem DivFree.lipschitz (h : DivFree μ a Y) (ha : Bounded a) (hy : Field Y)
    (hc : LipschitzWith k χ) (hs : HasCompactSupport χ) :
    (∫ x, a x * fderiv ℝ χ x (Y x) ∂μ) = 0 := by
  let K := tsupport χ + closedBall (0:E) 1
  have cp : IsCompact K := IsCompact.add hs (isCompact_closedBall _ _)
  let u := smoothen μ χ
  have z (n) : (∫ x, a x * fderiv ℝ (u n) x (Y x) ∂μ) = 0 :=
    h _ (avg_smooth hc.continuous) (cp.of_isClosed_subset (isClosed_tsupport _)
      (smoothen_support hs n))
  obtain ⟨B,hB⟩ := ha.bound
  obtain ⟨C,hC⟩ := hy.bound
  have nn := (norm_nonneg _).trans (hB 0)
  have lim : Tendsto (fun n => ∫ x, a x * fderiv ℝ (u n) x (Y x) ∂μ) atTop
      (𝓝 (∫ x, a x * fderiv ℝ χ x (Y x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => B*(k*C))
      (fun n => (ha.meas.mul (hy.meas_diff _)).aestronglyMeasurable) ?_ ?_ ?_
    · rw [integrable_indicator_iff cp.measurableSet]
      exact integrableOn_const cp.measure_lt_top.ne
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,norm_mul]
        apply mul_le_mul (hB x) _ (norm_nonneg _) nn
        exact ((fderiv ℝ (u n) x).le_opNorm _).trans
          (mul_le_mul (smoothen_bound hc n x) (hC x) (norm_nonneg _) k.coe_nonneg)
      rw [indicator_of_notMem hx,fderiv_of_notMem_tsupport ℝ
        (show x ∉ tsupport (u n) from fun t => hx (smoothen_support hs n t))]
      simp
    filter_upwards [smoothen_diff (μ := μ) hc] with x hx
    exact tendsto_const_nhds.mul ((ContinuousLinearMap.apply ℝ ℝ (Y x)).continuous.continuousAt.tendsto.comp hx)
  simp_rw [z] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end QINilpotent.PaperII.Leaf

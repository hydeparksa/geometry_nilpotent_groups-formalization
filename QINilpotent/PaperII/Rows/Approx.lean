module

public import QINilpotent.PaperII.Rows.Product

/-! A bounded compactly supported test can be approximated in
integral norm by one smooth test of compact support. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}

open scoped Pointwise

theorem Bounded.local (ha : Bounded a) : LocallyIntegrable a μ := by
  obtain ⟨K,b⟩ := ha.bound
  apply (continuous_const (y := K)).locallyIntegrable.mono ha.meas.aestronglyMeasurable
  filter_upwards with x
  exact (b x).trans (Real.le_norm_self _)

theorem Bounded.integrable (ha : Bounded a) (hs : HasCompactSupport a) : Integrable a μ :=
  (ha.local.integrableOn_isCompact hs).integrable_of_forall_notMem_eq_zero
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)

theorem Bounded.approx (ha : Bounded a) (hs : HasCompactSupport a)
    (μ : Measure E) [IsAddHaarMeasure μ] {ε : ℝ} (he : 0 < ε) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∫ x, ‖a x - b x‖ ∂μ) < ε := by
  let K := tsupport a + closedBall (0:E) 1
  have cp : IsCompact K := IsCompact.add hs (isCompact_closedBall _ _)
  let u := smoothen μ a
  have h (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (bump E n).hasCompactSupport_normed.contDiff_convolution_left _
      (bump E n).contDiff_normed ha.local
  have r : ∀ᶠ n in atTop, (bump E n).rOut ≤ 2 * (bump E n).rIn := by
    filter_upwards with n
    exact (mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)).symm.le
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (a x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable shrink r ha.local
  obtain ⟨C,c⟩ := ha.bound
  have t : Tendsto (fun n => ∫ x, ‖a x - u n x‖ ∂μ) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => C+C)
      (fun n => (ha.meas.sub (h n).continuous.measurable).norm.aestronglyMeasurable) ?_ ?_ ?_
    · rw [integrable_indicator_iff cp.measurableSet]
      exact integrableOn_const cp.measure_lt_top.ne
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (c x) (avg_bound c))
      have zx : x ∉ tsupport a := fun e => hx
        ⟨x,e,0,by simp,add_zero _⟩
      have ux : x ∉ tsupport (u n) := fun e => hx (smoothen_support hs n e)
      simp [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport zx,
        image_eq_zero_of_notMem_tsupport ux]
    filter_upwards [lim] with x hx
    simpa using! (tendsto_const_nhds (x := a x) |>.sub hx).norm
  rw [integral_zero] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds he)).exists
  exact ⟨u n,h n,cp.of_isClosed_subset (isClosed_tsupport _) (smoothen_support hs n), hn⟩

end QINilpotent.PaperII.Leaf

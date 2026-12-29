module

public import QINilpotent.PaperI.AuditMoving.Linear

/-! Uniform comparison of fixed smooth weights pushed forward by nearby quotient maps. The observations may oscillate arbitrarily. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Perturbation
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Measure Metric
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℕ → E →L[ℝ] V} {p : E →L[ℝ] V}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {φ : E → ℝ} (cont : Continuous φ) (supp : HasCompactSupport φ)
    {B : ℕ → E →L[ℝ] E} (h : Tendsto B atTop (𝓝 (ContinuousLinearMap.id ℝ E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include h in
theorem jacobians : Tendsto (fun j => |(B j).det|) atTop (𝓝 1) := by
  have t := ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).tendsto _).comp h
  have u : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  rw [u] at t
  simpa only [abs_one,Function.comp_def] using t.abs

include cont supp

include h in
theorem compact_transfer {f : ℕ → E → ℝ} (hf : ∀ i, Continuous (f i))
    {M : ℝ} (hm : ∀ i y, ‖f i y‖ ≤ M) :
    Tendsto (fun i => (∫ y, φ y * f i (B i y) ∂μ) - (∫ y, φ y * f i y ∂μ))
      atTop (𝓝 0) := by
  let g (i : ℕ) (y : E) := (φ y - |(B i).det| * φ (B i y)) * f i (B i y)
  have hc (i : ℕ) : Continuous (g i) :=
    (cont.sub (continuous_const.mul (cont.comp (B i).continuous))).mul
      ((hf i).comp (B i).continuous)
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport φ) from supp).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨D,hD⟩ := supp.exists_bound_of_continuous cont
  have jac := jacobians h
  have close : ∀ᶠ i in atTop, ‖ContinuousLinearMap.id ℝ E - B i‖ < 1 / 2 := by
    have t := ((tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)).sub h).norm
    exact t.eventually (gt_mem_nhds (by rw [sub_self,norm_zero]; norm_num))
  let K := closedBall (0 : E) (2 * |R|)
  have hk : IsCompact K := isCompact_closedBall _ _
  have bound : ∀ᶠ i in atTop, ∀ᵐ y ∂μ, ‖g i y‖ ≤ K.indicator (fun _ => (D+2*D)*M) y := by
    filter_upwards [close,jac.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hi hd
    refine Eventually.of_forall fun y => ?_
    by_cases q : y ∈ K
    · have h₀ : 0 ≤ D := (norm_nonneg _).trans (hD y)
      unfold g
      rw [indicator_of_mem q,norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hD y) ?_)) (hm _ _)
        (norm_nonneg _) (by positivity)
      rw [norm_mul,Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul hd.le (hD _) (norm_nonneg _) (by norm_num)
    · have hy : 2 * |R| < ‖y‖ := by simpa [K] using q
      have hy₀ : y ∉ tsupport φ := by
        intro a
        have b : ‖y‖ ≤ R := hR _ a
        linarith [le_abs_self R,abs_nonneg R]
      have hy₁ : B i y ∉ tsupport φ := by
        intro a
        have b : ‖B i y‖ ≤ R := hR _ a
        have d : ‖y - B i y‖ ≤ 1 / 2 * ‖y‖ :=
          ((ContinuousLinearMap.id ℝ E - B i).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))
        linarith [norm_sub_norm_le y (B i y),le_abs_self R]
      simp [g,indicator_of_notMem q,image_eq_zero_of_notMem_tsupport hy₀,
        image_eq_zero_of_notMem_tsupport hy₁]
  have z : Tendsto (fun i => ∫ y, g i y ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (hc i).aestronglyMeasurable) bound
      ((integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne))
      (Eventually.of_forall fun y => ?_)
    have e : Tendsto (fun i => B i y) atTop (𝓝 y) := by
      exact ((ContinuousLinearMap.apply ℝ E y).continuous.tendsto _).comp h
    have t : Tendsto (fun i => φ y - |(B i).det| * φ (B i y)) atTop (𝓝 0) := by
      simpa only [one_mul,sub_self,Function.comp_def] using (tendsto_const_nhds (x := φ y)).sub
        (jac.mul ((cont.tendsto _).comp e))
    exact t.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (a := M) (Eventually.of_forall fun i => hm i _))
  refine z.congr' ?_
  filter_upwards [jac.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have good := abs_pos.mp hi
  have int : Integrable (fun y => φ y * f i y) μ :=
    (cont.mul (hf i)).integrable_of_hasCompactSupport supp.mul_right
  have left : Integrable (fun y => φ y * f i (B i y)) μ :=
    (cont.mul ((hf i).comp (B i).continuous)).integrable_of_hasCompactSupport supp.mul_right
  have right := (change_integrable μ good int).const_mul |(B i).det|
  rw [← change_variables μ good (f := fun y => φ y * f i y) (cont.mul (hf i)),← integral_const_mul,← integral_sub left right]
  simp only [g,sub_mul,mul_assoc]

theorem quotient_transfer (onto : Function.Surjective p)
    (conv : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (p x)))
    {f : ℕ → V → ℝ} (hf : ∀ i, Continuous (f i)) {M : ℝ} (hm : ∀ i y, ‖f i y‖ ≤ M) :
    Tendsto (fun i => (∫ y, φ y * f i (A i y) ∂μ) - (∫ y, φ y * f i (p y) ∂μ))
      atTop (𝓝 0) := by
  obtain ⟨B,hB,e⟩ := near_identity onto conv
  simp_rw [e]
  exact compact_transfer μ cont supp hB (fun i => (hf i).comp p.continuous)
    (M := M) (fun i y => hm _ _)

end QINilpotent.PaperI.Moving.Perturbation

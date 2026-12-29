module

public import QINilpotent.PaperII.Rows.Average

/-! Move the translation to the kernel by right invariance.
On each compact set of basepoints the integrals have a common
compact support in the integration variable. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [Measure.IsHaarMeasure ν]
    {q : G → ℝ} {k : ℝ≥0}
open Weak

open scoped Pointwise

theorem leftAvg_smooth (H : Stratified e D i c) (φ : Mollifier e ν) (hq : Continuous q) :
    smooth e (leftAvg φ q) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D ν H.smooth
  let u (y : G) := (e.exp.symm y,q y)
  let P (p : L × L × ℝ) : ℝ × L :=
    (φ.test.val (e.exp p.2.1 * e.exp (-p.1)) * p.2.2,0)
  have hc : Continuous u := e.exp.symm.continuous.prodMk hq
  have sm : ContDiff ℝ ∞ P :=
    (((smoothLaw.pair H.smooth (Weak.test_smooth φ.test)).comp
      (contDiff_snd.fst.prodMk contDiff_fst.neg)).mul contDiff_snd.snd).prodMk contDiff_const
  unfold smooth
  rw [contDiff_iff_contDiffAt]
  intro z
  let S := tsupport φ.test.val * e.exp '' closedBall z 1
  have cp : IsCompact S := IsCompact.mul (test_compact φ.test)
    ((isCompact_closedBall _ _).image e.exp.continuous)
  let π := ContinuousLinearMap.fst ℝ ℝ L
  have g := π.contDiff.comp (Profile.smooth_integral ν cp hc sm)
  refine g.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds z zero_lt_one] with a ha
  have int : IntegrableOn (fun y => P (a,u y)) S ν :=
    (sm.continuous.comp (continuous_const.prodMk hc)).continuousOn.integrableOn_compact cp
  change leftAvg φ q (e.exp a) = π (∫ y in S, P (a,u y) ∂ν)
  rw [← π.integral_comp_comm int]
  have eq (y : G) : π (P (a,u y)) = φ.test.val (y * (e.exp a)⁻¹) * q y := by
    change φ.test.val (e.exp (e.exp.symm y) * e.exp (-a)) * q y = _
    rw [e.exp.apply_symm_apply,e.neg]
  simp_rw [eq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_mul_right_eq_self (fun y => φ.test.val (y * (e.exp a)⁻¹) * q y) (e.exp a)]
  · simp [leftAvg]
  intro y hy
  have m : y * (e.exp a)⁻¹ ∉ tsupport φ.test.val :=
    fun h => hy ⟨_,h,_,mem_image_of_mem e.exp ha,inv_mul_cancel_right ..⟩
  rw [image_eq_zero_of_notMem_tsupport m,zero_mul]

theorem left_approx [IsIsometricSMul G G] (H : Stratified e D i c)
    (ν : Measure G) [Measure.IsHaarMeasure ν] (hq : LipschitzWith k q) :
    ∃ b : ℕ → G → ℝ, (∀ n, smooth e (b n)) ∧ (∀ n, LipschitzWith k (b n)) ∧
      ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (q x)) := by
  choose φ hφ using fun n => Mollifier.small e ν
    (ball_mem_nhds (1:G) (bump ℝ n).rOut_pos)
  refine ⟨fun n => leftAvg (φ n) q,fun _ => leftAvg_smooth H _ hq.continuous,
    fun _ => leftAvg_lip _ hq,fun x => leftAvg_limit ?_ hq.continuous x⟩
  intro U hu
  obtain ⟨ε,he,t⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [(shrink (E := ℝ)).eventually (gt_mem_nhds he)] with n hn
  exact (hφ n).trans ((ball_subset_ball (le_of_lt hn)).trans t)

end QINilpotent.PaperII.Leaf

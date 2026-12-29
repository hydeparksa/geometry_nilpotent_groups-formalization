module

public import QINilpotent.PaperII.JetComparison.Scale

/-! The displacement of the mean and the error in its scaled
differential are bounded by a local integral of the original
displacement. The coefficient is uniform down to scale zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}

theorem scale_bound {R S : ℝ} (hw : Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ F : G → G, Continuous F →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e F y‖ ≤ S) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ g ∈ ball (1 : G) 2,
      ‖Stratified.displacement e (φ.mean H F r) g‖ ≤ B ∧
      (scaleError φ H F r g)^2 ≤ C *
        sample D μ (fun x => ‖Stratified.displacement e F x‖^2) r R g := by
  obtain ⟨W,hc,hw,sub⟩ := hw
  obtain ⟨B,C,hb,hc',h⟩ := origin_window φ H hc hw sub hS
  refine ⟨B,C,hb,hc',fun F hf hF r hr hr' g hg => ?_⟩
  have sm : r*R ≤ R := mul_le_of_le_one_left hR hr'
  have lift (y : G) (hy : y ∈ ball (1 : G) R) : dist (D.δ r y) 1 ≤ R := by
    simpa only [map_one] using (D.scale hr y 1).trans_le
      ((mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hr.le).trans sm)
  have bd (y : G) (hy : y ∈ ball (1 : G) R) :
      ‖logDiff e (D.δ r) (chartMap D F r g) y‖ ≤ S := by
    rw [chart_log]
    apply hF
    rw [mem_closedBall,add_comm]
    exact (dist_triangle _ g _).trans (add_le_add
      ((travel D hr hy g).le.trans sm) (mem_ball.mp hg).le)
  obtain ⟨b,d⟩ := h _ _ (chart_cont D hf hr g) (D.continuous hr) lift bd
  rw [origin,Prod.norm_def,chart_mean φ H hf hr,map_one,mul_one] at b
  simp_rw [chart_log] at d
  exact ⟨(max_le_iff.mp b).1,(pow_le_pow_left₀
    ((norm_nonneg _).trans (le_max_left _ _)) (chart_error φ H hf hr g) 2).trans d⟩

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem scale_cont (hf : Continuous F) (hr : 0 < r) : Continuous (scaleError φ H F r) := by
  have sm := φ.smooth_at_scale H hf hr
  have ck : Continuous (Stratified.displacement e (φ.mean H F r)) :=
    e.exp.symm.continuous.comp (continuous_id.inv.mul sm.continuous)
  exact ck.norm.max ((((sm.smooth_jacobian H.smooth).continuous.sub continuous_const).clm_comp
    continuous_const).norm)

variable [SecondCountableTopology G]

theorem scale_integral {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hf : Continuous F)
    (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ g ∈ ball (1 : G) 2,
      (scaleError φ H F r g)^2 ≤ C *
        sample D μ (fun x => ‖Stratified.displacement e F x‖^2) r R g) :
    (∫ g in ball (1 : G) 2, (scaleError φ H F r g)^2 ∂μ) ≤
      C * μ.real (ball (1 : G) R) * logMass μ e F (2+R) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := Weak.haar_right e D μ H.smooth
  have ck : Continuous (Stratified.displacement e F) :=
    e.exp.symm.continuous.comp (continuous_id.inv.mul hf)
  have hw := field_continuous μ (ck.norm.pow 2)
  have int : IntegrableOn (fun g => (scaleError φ H F r g)^2) (ball (1 : G) 2) μ :=
    (((scale_cont φ H hf hr).pow 2).continuousOn.integrableOn_compact
      (compact_ball_one D 2)).mono_set ball_subset_closedBall
  refine (setIntegral_mono_on int ((sample_integrable D μ hw hr 2 R).const_mul C)
    measurableSet_ball h).trans ?_
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sample_upper D μ hw (fun _ => sq_nonneg _) hr
    (add_le_add_right (mul_le_of_le_one_left hR hr') _)) hC

end QINilpotent.PaperII.Energy

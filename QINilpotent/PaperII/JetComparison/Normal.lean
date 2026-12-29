module

public import QINilpotent.PaperII.JetComparison.Smooth

/-! Estimate the normalised spatial and time derivatives by comparing
the centred rescaling to the identity on the fixed window. -/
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

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem origin_id :
    origin φ H id = (0,ContinuousLinearMap.id ℝ L,0) := by
  have eq : e.logHom e (MonoidHom.id G) continuous_id = ContinuousLinearMap.id ℝ L := by
    ext x
    rw [e.logHom_apply]
    exact e.exp.symm_apply_apply _
  exact (origin_hom φ H (MonoidHom.id G) continuous_id).trans (by rw [eq])

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem relative_error (F : G → G) (r : ℝ) (x : G) :
    normalError φ H F r x ≤ dist (origin φ H (rescale D F x r)) (origin φ H id) := by
  rw [origin_id,origin,Prod.dist_eq,Prod.dist_eq,dist_zero_right,dist_zero_right,dist_eq_norm]
  exact le_max_right _ _

theorem pointwise_normal {R : ℝ} (hw : Window φ D R) (K : ℝ≥0) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ F : G → G, LipschitzWith K F →
      ∀ r : ℝ, 0 < r → ∀ g : G,
        (‖φ.normalSpace H F r g‖ ≤ B ∧ ‖φ.normalTime H F r g‖ ≤ B) ∧
        (normalError φ H F r g)^2 ≤ C *
          ∫ y in ball (1 : G) R, ‖relativeLog e D F r g y‖^2 ∂μ := by
  obtain ⟨W,hc,hw,sub⟩ := hw
  obtain ⟨S,hs,h⟩ := based_bound (D := D) e K R
  obtain ⟨M,C,hm,hC,cmp⟩ := origin_window φ H hc hw sub hs
  refine ⟨M,C,hm,hC,fun F hf r hr g => ?_⟩
  have a := rescale_lip D hf g hr
  obtain ⟨b,d⟩ := cmp _ id a.continuous continuous_id (fun _ hy => (mem_ball.mp hy).le)
    (fun y hy => h _ a (rescale_one D F g r) y (ball_subset_closedBall hy))
  rw [origin,Prod.norm_def,Prod.norm_def] at b
  exact ⟨max_le_iff.mp (max_le_iff.mp b).2,(pow_le_pow_left₀
    ((norm_nonneg _).trans (le_max_right _ _)) (relative_error φ H F r g) 2).trans d⟩

variable [SecondCountableTopology G]

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem integral_relative {R : ℝ} (hf : Continuous F) (hr : 0 < r) {d : ℝ}
    (h : ∀ y ∈ closedBall (1 : G) R,
      (∫ g in ball (1 : G) s, ‖relativeLog e D F r g y‖^2 ∂μ) ≤ d) :
    IntegrableOn (fun g => ∫ y in ball (1 : G) R, ‖relativeLog e D F r g y‖^2 ∂μ)
      (ball (1 : G) s) μ ∧
    (∫ g in ball (1 : G) s, ∫ y in ball (1 : G) R, ‖relativeLog e D F r g y‖^2 ∂μ ∂μ) ≤
      μ.real (ball (1 : G) R) * d := by
  let f (g y : G) := ‖relativeLog e D F r g y‖^2
  have cont : Continuous (Function.uncurry f) := (relative_cont e D hf hr).norm.pow _
  have int : Integrable (Function.uncurry f)
      ((μ.restrict (ball (1 : G) s)).prod (μ.restrict (ball (1 : G) R))) := by
    rw [Measure.prod_restrict]
    exact (cont.continuousOn.integrableOn_compact
      ((compact_ball_one D s).prod (compact_ball_one D R))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
  refine ⟨int.integral_prod_left,?_⟩
  rw [integral_integral_swap int,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on int.integral_prod_right (integrableOn_const (finite_ball D μ _))
    measurableSet_ball (fun y hy => h y (ball_subset_closedBall hy))

variable [FiniteDimensional ℝ V]

theorem normal_estimate (K : ℝ≥0) :
    ∃ R M C : ℝ, 1 ≤ R ∧ 0 ≤ M ∧ 0 ≤ C ∧ ∀ U, R ≤ U → ∀ B : G ≃ G, LipschitzWith K B →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        (∀ g, ‖φ.normalSpace H B r g‖ ≤ M ∧ ‖φ.normalTime H B r g‖ ≤ M) ∧
        (∫ g in ball (1 : G) 2, (normalError φ H B r g)^2 ∂μ) ≤ C * energy H μ B U := by
  obtain ⟨R,_,hw⟩ := window_exists φ H
  obtain ⟨M,C,hM,hC,h⟩ := pointwise_normal φ H hw K
  obtain ⟨T,A,hT,hA,c⟩ := compare_relative H μ K R
  refine ⟨2+T,M,C*(μ.real (ball (1 : G) R)*A),by linarith,hM,by positivity,
    fun U hU B hf r hr hr' => ⟨fun g => (h _ hf r hr g).1,?_⟩⟩
  have u : 2 + r*T ≤ U := (add_le_add_right
    (mul_le_of_le_one_left (by linarith : 0 ≤ T) hr') _).trans hU
  obtain ⟨i,b⟩ := integral_relative hf.continuous hr (c B hf r hr 2 U u)
  have f : IntegrableOn (fun g => (normalError φ H B r g)^2) (ball (1 : G) 2) μ :=
    (((normalError_cont φ H hf.continuous hr).pow 2).continuousOn.integrableOn_compact
      (compact_ball_one D 2)).mono_set ball_subset_closedBall
  refine (integral_mono f (i.const_mul C) (fun g => (h _ hf r hr g).2)).trans ?_
  rw [integral_const_mul,mul_assoc C,mul_assoc (μ.real _)]
  exact mul_le_mul_of_nonneg_left b hC

end QINilpotent.PaperII.Energy

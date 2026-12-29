module

public import QINilpotent.PaperII.Decay.Translation

/-! Mean square error of smoothing. Both the Jensen estimate and
the exchange of integrals use only compact sets. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {K J : ℝ≥0}
    {r s : ℝ}

open Energy

omit [SecondCountableTopology G] [IsIsometricSMul G G] [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] in
theorem mollifier_square (φ : Mollifier e μ) {f : G → V} (hf : Continuous f) :
    ‖∫ y, φ.test.val y • f y ∂μ‖^2 ≤ ∫ y, φ.test.val y * ‖f y‖^2 ∂μ := by
  let w := φ.test.val
  let a := fun x => Real.sqrt (w x)
  have hc : Continuous a := (test_cont φ.test).sqrt
  have b (x) : a x^2 = w x := Real.sq_sqrt (φ.nonneg x)
  have m : MemLp a 2 μ := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    simp only [b]
    exact (test_cont φ.test).integrable_of_hasCompactSupport (test_compact φ.test)
  have n : MemLp (fun x => a x * ‖f x‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hc.mul hf.norm).aestronglyMeasurable).mpr ?_
    change Integrable (fun x => (a x * ‖f x‖)^2) μ
    simp only [mul_pow,b]
    exact ((test_cont φ.test).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (test_compact φ.test).mul_right
  have h := cauchy_sq m n
  have mass : (∫ y, w y ∂μ) = 1 := φ.mass
  simp only [← mul_assoc,← sq,mul_pow,b,mass,one_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) _).trans ?_
  have nn (x : G) : ‖φ.test.val x‖ = w x := Real.norm_of_nonneg (φ.nonneg x)
  simpa only [norm_smul,nn] using h

variable [FiniteDimensional ℝ V]

omit [SecondCountableTopology G] in
theorem smooth_error (φ : Mollifier e μ) (hr : tsupport φ.test.val ⊆ ball (1 : G) r)
    (hf : LocallyLipschitz F) (g : G) :
    ‖smoothed H φ F g - H.offset F g‖^2 ≤
      ∫ y in ball (1 : G) r, φ.test.val y * ‖H.offset F (g*y) - H.offset F g‖^2 ∂μ := by
  let f := fun y => H.offset F (g*y)
  have hc : Continuous f := (H.offset_local hf).continuous.comp (continuous_const.mul continuous_id)
  have a : Integrable (fun y => φ.test.val y • f y) μ :=
    ((test_cont φ.test).smul hc).integrable_of_hasCompactSupport (test_compact φ.test).smul_right
  have b := (test_cont φ.test).integrable_of_hasCompactSupport (μ := μ) (test_compact φ.test)
  have h := mollifier_square μ φ (f := fun y => f y - H.offset F g) (hc.sub continuous_const)
  simp only [smul_sub] at h
  rw [integral_sub a (b.smul_const (H.offset F g)),integral_smul_const,φ.mass,one_smul] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ.test.val from
      fun t => hy (hr t)),zero_mul])]
  exact h

theorem weighted_error (φ : Mollifier e μ) (hr : tsupport φ.test.val ⊆ ball (1 : G) r)
    (hf : LocallyLipschitz F) {d a : ℝ} {b : V}
    (h : ∀ y ∈ closedBall (1 : G) r,
      (∫ g in ball (1 : G) s, ‖H.offset F (g*y) - H.offset F g‖^2 ∂μ) ≤ d)
    (q : ∀ g ∈ ball (1 : G) s, ‖smoothed H φ F g - b‖ ≤ a) :
    oscillation H μ F b s ≤ 2 * (d + μ.real (ball (1 : G) s) * a^2) := by
  let f := fun g y => φ.test.val y * ‖H.offset F (g*y) - H.offset F g‖^2
  have co := (H.offset_local hf).continuous
  have cont : Continuous (Function.uncurry f) :=
    ((test_cont φ.test).comp continuous_snd).mul
      (((co.comp (continuous_fst.mul continuous_snd)).sub (co.comp continuous_fst)).norm.pow 2)
  have int : Integrable (Function.uncurry f)
      ((μ.restrict (ball (1 : G) s)).prod (μ.restrict (ball (1 : G) r))) := by
    rw [Measure.prod_restrict]
    exact (cont.continuousOn.integrableOn_compact
      ((compact_ball_one D s).prod (compact_ball_one D r))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have iφ := (test_cont φ.test).integrable_of_hasCompactSupport (μ := μ) (test_compact φ.test)
  have k : (∫ g in ball (1 : G) s, ∫ y in ball (1 : G) r, f g y ∂μ ∂μ) ≤ d := by
    rw [integral_integral_swap int]
    refine (setIntegral_mono_on int.integral_prod_right (iφ.mul_const d).integrableOn
      measurableSet_ball (fun y hy => ?_)).trans ?_
    · simp only [Function.uncurry,f]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h y (ball_subset_closedBall hy)) (φ.nonneg y)
    · rw [integral_mul_const,setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => image_eq_zero_of_notMem_tsupport (fun t => hy (hr t))),φ.mass,one_mul]
  have i₁ := int.integral_prod_left
  have i₂ : IntegrableOn (fun _ => a^2) (ball (1 : G) s) μ := integrableOn_const (finite_ball D μ _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((i₁.fun_add i₂).const_mul 2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with g hg
    rw [← sub_add_sub_cancel (H.offset F g) (smoothed H φ F g) b]
    refine (sq_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_
      (pow_le_pow_left₀ (norm_nonneg _) (q g hg) _)) (by norm_num))
    rw [norm_sub_rev]
    exact smooth_error H μ φ hr hf g
  · rw [integral_const_mul,integral_add i₁ i₂,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left k _) (by norm_num)

end QINilpotent.PaperII.Decay

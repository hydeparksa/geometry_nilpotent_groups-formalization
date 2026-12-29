module

public import QINilpotent.PaperII.Energy.LocalEstimate

/-! Estimate the term from differentiating the cut-off, in the
operator norm before projection to the Euclidean matrix space. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (A : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))

noncomputable def normalEnergy (F : G → G) :=
  ∫ x in ball (1 : G) 1, ‖normalPart v A (gradient H F x)‖^2 ∂μ

variable {φ : Weak.Kernel e} {C : ℝ}

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem split_cut (hφ : Cut e r s φ) (F : G → G) (x : G) (hc : ‖cutDifferential i φ x‖ ≤ C) :
    ‖normalPart v A (localGradient H F φ x)‖^2 ≤
      2 * ‖normalPart v A (gradient H F x)‖^2 +
      2 * (‖normalPart v A‖ * C)^2 * ‖H.offset F x - 0‖^2 := by
  let T := normalPart v A
  have b : ‖T (localGradient H F φ x)‖ ≤
      ‖T (gradient H F x)‖ + ‖T‖ * C * ‖H.offset F x‖ := by
    rw [localGradient,map_add,map_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((T.le_opNorm _).trans ?_))
    · rw [norm_smul,Real.norm_of_nonneg (hφ.range x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ.range x).2
    · rw [ContinuousLinearMap.norm_smulRight_apply,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (norm_nonneg _)
  rw [sub_zero]
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  rw [mul_assoc (2 : ℝ),← mul_pow]
  nlinarith [sq_nonneg (‖T (gradient H F x)‖ - ‖T‖ * C * ‖H.offset F x‖)]

theorem normal_integrable (hf : LocallyLipschitz F) (R : ℝ) :
    IntegrableOn (fun x => ‖normalPart v A (gradient H F x)‖^2) (ball (1 : G) R) μ := by
  have a := (gradient_field H μ hf).postcomp
    (P := fun w => ‖normalPart v A w‖^2) (by fun_prop)
  exact (a.integrable.integrableOn_isCompact (compact_ball_one D R)).mono_set
    ball_subset_closedBall

theorem local_upper (hφ : Cut e (1/2) 1 φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : G → G, LocallyLipschitz F →
      (∫ x, ‖normalPart v A (localGradient H F φ x)‖^2 ∂μ) ≤
        2 * normalEnergy H μ v A F + B * oscillation H μ F 0 1 := by
  obtain ⟨C,hC⟩ := (compact_ball_one D 1).exists_bound_of_continuousOn
    (continuous_cut H φ).continuousOn
  let B := 2 * (‖normalPart v A‖ * C)^2
  refine ⟨B,by unfold B; positivity,fun F hf => ?_⟩
  have z (x : G) (hx : x ∉ ball (1 : G) 1) :
      ‖normalPart v A (localGradient H F φ x)‖^2 = 0 := by
    rw [localGradient_out H (mt (@hφ.support x) hx)]
    simp
  have a := (normal_integrable H μ v A hf 1).const_mul 2
  have b := (offset_integrable H μ hf.continuous 0 1).const_mul B
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z,normalEnergy,oscillation,
    ← integral_const_mul,← integral_const_mul,← integral_add a b]
  exact setIntegral_mono_on (local_square H μ (normalPart v A) hf φ).integrableOn
    (a.add b) measurableSet_ball (fun x hx =>
      split_cut H v A hφ F x (hC x (ball_subset_closedBall hx)))

end QINilpotent.PaperII.Energy

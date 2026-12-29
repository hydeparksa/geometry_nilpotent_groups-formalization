module

public import QINilpotent.PaperII.Energy.WeakGradient

/-! Apply the projected gradient inequality to a cut-off times the
displacement and retain the inner ball. -/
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

open Sobolev
variable {φ : Weak.Kernel e}

include H in
omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem matrix_estimate (ha : Projected.noRankOne A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ι → G → ℝ) (X : G → EuclideanSpace ℝ (ι × ι)),
      HasGradient (e := e) (i := i) v μ u X →
      (∫ x, ‖X x‖^2 ∂μ) ≤ C * ∫ x, ‖Aᗮ.starProjection (X x)‖^2 ∂μ := by
  obtain ⟨C,hC,h⟩ := weak_gradient A H v μ ha
  refine ⟨C^2,sq_nonneg _,fun u X g => ?_⟩
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h u X g) 2
  unfold normTwo at b
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at b
  exact b

theorem local_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : (V →L[ℝ] V) →L[ℝ] E) (hf : LocallyLipschitz F)
    (φ : Weak.Kernel e) :
    Integrable (fun x => ‖T (localGradient H F φ x)‖^2) μ := by
  have f := (local_field H μ hf φ).postcomp T.continuous
  exact (memLp_two_iff_integrable_sq_norm f.measurable).mp (field_square μ f (Weak.test_compact φ)
    (by intro x hx; simp [localGradient_out H hx]))

theorem local_lower (hf : LocallyLipschitz F) (hφ : Cut e r s φ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ T, ‖T‖^2 ≤ C * ‖entries v T‖^2) :
    energy H μ F r ≤ C * ∫ x, ‖entries v (localGradient H F φ x)‖^2 ∂μ := by
  have int := local_square H μ (entries v) hf φ
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (integrable_sq H μ hf r) (int.const_mul C).integrableOn
    measurableSet_ball ?_).trans (integral_mono_measure restrict_le_self
      (Eventually.of_forall fun _ => mul_nonneg hc (sq_nonneg _)) (int.const_mul C))
  intro x hx
  rw [localGradient_at H (hφ.one x hx),one_smul]
  exact h _

theorem local_projected (ha : Projected.noRankOne A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, LocallyLipschitz F →
      ∀ φ : Weak.Kernel e, Cut e (1/2) 1 φ →
        energy H μ F (1/2) ≤ C * ∫ x, ‖normalPart v A (localGradient H F φ x)‖^2 ∂μ := by
  obtain ⟨c,hc,bd⟩ := matrix_estimate H μ v A ha
  obtain ⟨k,hk,h⟩ := entries_bound v
  refine ⟨k*c,mul_nonneg hk hc,fun F hf φ hφ => ?_⟩
  rw [mul_assoc]
  exact (local_lower H μ v hf hφ hk h).trans (mul_le_mul_of_nonneg_left
    (bd _ _ (local_matrix H μ v hf φ)) hk)

end QINilpotent.PaperII.Energy

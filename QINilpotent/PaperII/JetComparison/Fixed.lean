module

public import QINilpotent.PaperII.JetComparison.Sample

/-! At fixed width undo the input dilation. The coefficient is
allowed to depend on this width. This is the bound needed for the
Taylor estimate. -/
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

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include H in
theorem undo (hr : 0 < r) (T : L →L[ℝ] L) :
    ‖T‖ ≤ ‖T.comp (D.linear e r)‖ * ‖D.linear e r⁻¹‖ := by
  have eq : (T.comp (D.linear e r)).comp (D.linear e r⁻¹) = T := by
    ext x
    have e1 : D.linear e r (D.linear e r⁻¹ x) = x := by
      apply e.exp.injective
      rw [D.linear_exp e hr,D.linear_exp e (inv_pos.mpr hr),H.generates.inverse hr]
    exact congrArg T e1
  conv_lhs => rw [← eq]
  exact (T.comp (D.linear e r)).opNorm_comp_le (D.linear e r⁻¹)

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem unscaled_error (hr : 0 < r) (F : G → G) (x : G) :
    ‖Stratified.displacement e (φ.mean H F r) x‖^2 +
      ‖Weak.jacobian e (φ.mean H F r) x - ContinuousLinearMap.id ℝ L‖^2 ≤
        (1+‖D.linear e r⁻¹‖^2) * (scaleError φ H F r x)^2 := by
  rw [add_mul,one_mul,mul_comm (‖D.linear e r⁻¹‖^2),← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((undo H hr _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2)

variable [SecondCountableTopology G]

theorem fixed_estimate {R S : ℝ} (hw : Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, Continuous F →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e F y‖ ≤ S) →
      ∀ x ∈ ball (1 : G) 2,
      ‖Stratified.displacement e (φ.mean H F r) x‖^2 +
      ‖Weak.jacobian e (φ.mean H F r) x - ContinuousLinearMap.id ℝ L‖^2 ≤
        C * logMass μ e F (2+R) := by
  obtain ⟨_,P,_,hP,h⟩ := scale_bound φ H hw hR hS
  have pos := scaleFactor_pos D μ hr
  refine ⟨(1+‖D.linear e r⁻¹‖^2)*(P * scaleFactor D μ hr),by positivity,
    fun F hf bound x hx => ?_⟩
  have ck : Continuous (Stratified.displacement e F) :=
    e.exp.symm.continuous.comp (continuous_id.inv.mul hf)
  rw [mul_assoc,mul_assoc P]
  refine (unscaled_error φ H hr F x).trans (mul_le_mul_of_nonneg_left
    ((h F hf bound r hr hr' x hx).2.trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (sample_le D μ (ck.norm.pow 2)
    (fun _ => sq_nonneg _) hr hR hr' hx) hP

theorem displacement_estimate {R S : ℝ} (hw : Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ F : G → G, Continuous F →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e F y‖ ≤ S) →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
      (∀ x ∈ ball (1 : G) 2, ‖Stratified.displacement e (φ.mean H F r) x‖ ≤ B) ∧
      logMass μ e (φ.mean H F r) 2 ≤ C * logMass μ e F (2+R) := by
  obtain ⟨B,C,hb,hc,h⟩ := scale_bound φ H hw hR hS
  refine ⟨B,C * μ.real (ball (1 : G) R),hb,by positivity,fun F hf hF r hr hr' =>
    ⟨fun x hx => (h F hf hF r hr hr' x hx).1,?_⟩⟩
  have a := scale_integral φ H hR hc hf hr hr' (fun g hg => (h F hf hF r hr hr' g hg).2)
  have ck : Continuous (Stratified.displacement e (φ.mean H F r)) :=
    e.exp.symm.continuous.comp (continuous_id.inv.mul (φ.smooth_at_scale H hf hr).continuous)
  have int {f : G → ℝ} (c : Continuous f) : IntegrableOn f (ball (1 : G) 2) μ :=
    (c.continuousOn.integrableOn_compact (compact_ball_one D 2)).mono_set ball_subset_closedBall
  exact (integral_mono (int (ck.norm.pow 2)) (int ((scale_cont φ H hf hr).pow 2))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)).trans a

end QINilpotent.PaperII.Energy

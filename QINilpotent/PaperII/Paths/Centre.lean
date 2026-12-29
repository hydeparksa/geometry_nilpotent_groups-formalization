module

public import QINilpotent.PaperII.Paths.Endpoints

/-! Choose one point at which to centre the target. For a fixed
relative point the comparison was in the base variable. Fubini gives
a base point which works on the whole smaller ball. -/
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
    {T a : ℝ}

include H in
omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem centred_identity (B : G ≃ G) (g y : G) :
    Stratified.displacement e (moved B (g * (B g)⁻¹) 1) (g*y) =
      relativeLog e D B 1 g y := by
  have inv (z : G) : (D.δ 1).symm z = z := (D.δ 1).symm_apply_eq.mpr (delta_one H _).symm
  simp only [relativeLog,Stratified.displacement,rescale,inv,delta_one H,mul_inv_rev]
  apply congrArg e.exp.symm
  change _ * (g * (B g)⁻¹ * B (1 * (g*y))) = _
  group

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [FiniteDimensional ℝ L] in
theorem relative_point {g x : G} (hg : g ∈ ball (1 : G) s) (hx : x ∈ ball (1 : G) r) :
    g⁻¹ * x ∈ ball (1 : G) (r+s) := by
  rw [mem_ball,← dist_mul_left g,mul_inv_cancel_left,mul_one]
  rw [mem_ball,dist_comm] at hg
  exact (dist_triangle x 1 g).trans_lt (add_lt_add (mem_ball.mp hx) hg)

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
include D in
theorem good_centre {U : ℝ} (hf : Continuous F) {d : ℝ}
    (h : ∀ y ∈ closedBall (1 : G) U,
      (∫ g in ball (1 : G) 1, ‖relativeLog e D F 1 g y‖^2 ∂μ) ≤ d) :
    ∃ g ∈ ball (1 : G) 1,
      (∫ y in ball (1 : G) U, ‖relativeLog e D F 1 g y‖^2 ∂μ) ≤
        (μ.real (ball (1 : G) 1))⁻¹ * μ.real (ball (1 : G) U) * d := by
  let f (g y : G) := ‖relativeLog e D F 1 g y‖^2
  have cont : Continuous (Function.uncurry f) := (relative_cont e D hf zero_lt_one).norm.pow _
  have int : Integrable (Function.uncurry f)
      ((μ.restrict (ball (1 : G) 1)).prod (μ.restrict (ball (1 : G) U))) := by
    rw [Measure.prod_restrict]
    exact (cont.continuousOn.integrableOn_compact
      ((compact_ball_one D 1).prod (compact_ball_one D U))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
  obtain ⟨g,hg,b⟩ := exists_le_setAverage (measure_ball_pos μ 1 zero_lt_one).ne'
    (finite_ball D μ 1) int.integral_prod_left
  refine ⟨g,hg,b.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  change (∫ x in ball (1 : G) 1, ∫ y in ball (1 : G) U, f x y ∂μ ∂μ) ≤ _
  rw [integral_integral_swap int,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on int.integral_prod_right (integrableOn_const (finite_ball D μ _))
    measurableSet_ball (fun y hy => h y (ball_subset_closedBall hy))

include H in
omit [FiniteDimensional ℝ V] [SecondCountableTopology G] in
theorem centre_restrict (hf : LipschitzWith K B) {g : G} (hg : g ∈ ball (1 : G) 1) (r : ℝ) :
    (∫ x in ball (1 : G) r, ‖Stratified.displacement e (moved B (g * (B g)⁻¹) 1) x‖^2 ∂μ) ≤
      ∫ y in ball (1 : G) (r+1), ‖relativeLog e D B 1 g y‖^2 ∂μ := by
  rw [← (measurePreserving_mul_left μ g).setIntegral_preimage_emb
    (MeasurableEquiv.mulLeft g).measurableEmbedding]
  simp_rw [centred_identity H]
  have cont := (H.displacement_local (rescale_lip D hf g zero_lt_one).locallyLipschitz).continuous
  refine integral_mono_measure (restrict_mono ?_ le_rfl) (Eventually.of_forall fun _ =>
    sq_nonneg _) (((cont.norm.pow 2).continuousOn.integrableOn_compact
      (compact_ball_one D (r+1))).mono_set ball_subset_closedBall)
  intro x hx
  simpa only [inv_mul_cancel_left] using relative_point hg (show g*x ∈ ball (1 : G) r from hx)

end QINilpotent.PaperII.Energy

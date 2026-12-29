module

public import QINilpotent.PaperII.Decay.Uniform

/-! The endpoint estimate on horizontal paths controls right
translations of the horizontal displacement at every scale. -/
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
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {r s : ℝ}

open Energy

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem offset_difference (F : G → G) (hr : 0 < r) (g z : G) :
    H.offset F (g * D.δ r z) - H.offset F g = r • H.first (relativeLog e D F r g z) := by
  have eq : H.first (relativeLog e D F r g z) =
      H.offset (QINilpotent.PaperII.rescale D F g r) z :=
    H.injective ((H.incl_first _).trans (H.offset_layer _ _).symm)
  rw [eq,Stratified.offset,Stratified.offset,Stratified.offset,
    projected_rescale H.horizontal F g hr,H.horizontal.add,H.horizontal.scale hr,
    smul_sub,smul_inv_smul₀ hr.ne']
  abel

theorem translation_bound (K : ℝ≥0) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (B : G ≃ G), LipschitzWith K B →
      ∀ r : ℝ, 0 < r → ∀ s R : ℝ, s + r*T ≤ R → ∀ y ∈ closedBall (1 : G) r,
      (∫ g in ball (1 : G) s, ‖H.offset B (g*y) - H.offset B g‖^2 ∂μ) ≤
        C * r^2 * energy H μ B R := by
  obtain ⟨T,C,ht,hc,h⟩ := compare_relative H μ K 1
  let f := H.first.toContinuousLinearMap
  refine ⟨T,‖f‖^2*C,ht,by positivity,fun B hf r hr s R hs y hy => ?_⟩
  let z := D.δ r⁻¹ y
  have yz : D.δ r z = y := H.generates.inverse hr y
  have dz : z ∈ closedBall (1 : G) 1 := by
    have d := D.scale hr z 1
    rw [yz,map_one] at d
    exact mem_closedBall.mpr ((mul_le_mul_iff_right₀ hr).mp (by
      rw [← d,mul_one]; exact mem_closedBall.mp hy))
  let w := fun g => relativeLog e D B r g z
  have cw : Continuous w := (relative_cont e D hf.continuous hr).comp
    (continuous_id.prodMk continuous_const)
  have ik : IntegrableOn (fun g => (r*‖f‖)^2 * ‖w g‖^2) (ball (1 : G) s) μ :=
    ((continuous_const.mul (cw.norm.pow 2)).continuousOn.integrableOn_compact
      (compact_ball_one D s)).mono_set ball_subset_closedBall
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ik ?_).trans ?_
  · filter_upwards with g
    rw [← yz,offset_difference H _ hr,norm_smul,Real.norm_of_nonneg hr.le,← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (f.le_opNorm _) hr.le) _
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h B hf r hr s R hs z dz)
      (sq_nonneg (r*‖f‖))).trans (le_of_eq (by ring))

end QINilpotent.PaperII.Decay

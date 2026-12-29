module

public import QINilpotent.PaperII.ShortDilation.Order
public import QINilpotent.PaperII.ShortGrowth.Source

/-! Bounded signed weights give bounded pairings against every family of dilates of one test. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}

omit [BorelSpace G] [IsHaarMeasure μ] [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G] in
theorem BallGrowth.rescaled (H : Stratified e D i c) (h : BallGrowth μ H.dimension m)
    (l : LocallyIntegrable m μ) (φ : Kernel e) :
    ∃ B : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ t : 0 < R,
      ‖∫ x, (Weak.rescale D t φ).val x • m x ∂μ‖ ≤ B := by
  obtain ⟨C,c,d⟩ := h
  obtain ⟨a,u⟩ := (test_compact φ).isCompact.isBounded.subset_closedBall 1
  obtain ⟨A,b⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  have p := (norm_nonneg _).trans (b 1)
  let r := max a 1
  have v : 1 ≤ r := le_max_right _ _
  refine ⟨A * (C * r^H.dimension),fun R s t => ?_⟩
  let M := (R^H.dimension)⁻¹ * A
  have k : 0 ≤ M := by unfold M; positivity
  have q : ∀ x, ‖(Weak.rescale D t φ).val x • m x‖ ≤ M * ‖m x‖ := by
    intro x
    simp only [Weak.rescale,norm_smul,H.det_dilation t,abs_of_pos (pow_pos t _),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos t _).le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b _) (by positivity)) (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 1 (R*r)) (fun x hx => ?_)]
  · have f := (l.integrableOn_isCompact (compact_ball_one D (R*r))).norm.const_mul M
    apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      f (ae_of_all _ q)).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (d _ (one_le_mul_of_one_le_of_one_le s v)) k).trans_eq
    unfold M
    rw [mul_pow]
    field_simp
  have z : φ.val (D.δ R⁻¹ x) = 0 := by
    by_contra n
    have e := mem_closedBall.mp (u (subset_tsupport _ n))
    rw [← map_one (D.δ R⁻¹),D.scale (inv_pos.mpr t)] at e
    exact hx (mem_closedBall.mpr ((inv_mul_le_iff₀ t).mp (e.trans (le_max_left _ _))))
  simp only [Weak.rescale,z,smul_zero,zero_smul,norm_zero]

end QINilpotent.PaperII.Short

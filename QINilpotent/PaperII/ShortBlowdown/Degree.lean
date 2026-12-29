module

public import QINilpotent.PaperII.ShortBlowdown.Linear
public import QINilpotent.PaperII.Degree.Tangent

/-! The signed degree of the projected map equals the degree of its asymptotic homomorphism, by the stability of signed integrals. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Degree Weak
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem ProperGrowth.scaled (g : ProperGrowth F) (D : Dilations G)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ y, dist (rescale D F 1 r y) 1 ≤ R → dist y 1 ≤ B := by
  obtain ⟨C,p,bound⟩ := g
  refine ⟨C * (R+1+dist (F 1) 1),fun r hr y hy => ?_⟩
  have pos := zero_lt_one.trans_le hr
  rw [← mul_le_mul_iff_right₀ pos,← D.scale pos,map_one,mul_left_comm]
  apply bound
  · exact one_le_mul_of_one_le_of_one_le hr (by linarith [dist_nonneg (x := F 1) (y := 1)])
  · refine (dist_triangle _ (F 1) _).trans ?_
    rw [← rescale_radius D F pos]
    nlinarith [mul_le_mul_of_nonneg_left hy pos.le,
      mul_le_mul_of_nonneg_right hr (dist_nonneg (x := F 1) (y := 1))]

variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]

theorem signed_infinity (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (inj : Function.Injective A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) (η : Kernel e) :
    signedIntegral vol e D F η = signedIntegral vol e D A η := by
  let P := rescale D F 1
  have lim := blowdown H hf ha close
  have g := growth H hf ha inj close
  obtain ⟨R,b⟩ := (test_compact η).isCompact.isBounded.subset_closedBall 1
  obtain ⟨B,h⟩ := g.scaled D (R := max R 0 + 1) (by positivity)
  have ub : ∀ᶠ r : ℝ in atTop, P r ⁻¹' tsupport η.val ⊆ closedBall 1 B := by
    filter_upwards [eventually_ge_atTop 1] with r hr y hy
    exact mem_closedBall.mpr <| h r hr y ((mem_closedBall.mp (b hy)).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  have sub : A ⁻¹' tsupport η.val ⊆ closedBall 1 B := by
    intro y hy
    have d := (mem_closedBall.mp (b hy)).trans (le_max_left _ (0 : ℝ))
    have ev := ((tendsto_pi_nhds.mp lim y).dist (tendsto_const_nhds (x := 1))).eventually
      (gt_mem_nhds (d.trans_lt (lt_add_one _)))
    obtain ⟨r,hr,l⟩ := ((eventually_ge_atTop 1).and ev).exists
    exact mem_closedBall.mpr (h r hr y l.le)
  have lip : ∀ᶠ r : ℝ in atTop, LocallyLipschitz (P r) :=
    (eventually_gt_atTop 0).mono fun _ hr => (rescale_lip D hf 1 hr).locallyLipschitz
  have eq := signed_limit H vol ha.locallyLipschitz lip (joint_limit hf lim) η
    (compact_ball_one D _) sub ub
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop 0).and eq).exists
  exact (signed_rescale H vol hf.locallyLipschitz (fun _ hs => g.compact D hf.continuous hs)
    1 hr η).symm.trans he

theorem degree (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (bij : Function.Bijective A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) :
    ProperGrowth F ∧ ∃ a : ℝ, a ≠ 0 ∧ hasDegree vol e D F a := by
  have d := det_ne e ha.continuous bij
  refine ⟨growth H hf ha bij.1 close,_,div_ne_zero d (abs_ne_zero.mpr d),fun η => ?_⟩
  exact (signed_infinity H vol hf ha bij.1 close η).trans (degree_linear H vol ha bij η)

end QINilpotent.PaperII.Short

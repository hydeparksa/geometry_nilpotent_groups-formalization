module

public import QINilpotent.PaperII.Decay.Interpolation

/-! Translated mollifiers are tests whose polynomial moments stay
uniformly close to evaluation at the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {θ : ℝ}

structure Probe (θ : ℝ) (ζ : Test e (ball (1 : G) 2)) : Prop where
  nonneg : 0 ≤ ζ.val
  mass : (∫ x, ζ.val x ∂μ) = 1
  support : tsupport ζ.val ⊆ ball (1 : G) (3*θ)

omit [SecondCountableTopology G] [FiniteDimensional ℝ L] in
include H in
theorem probe_exists (φ : Mollifier e μ) (hφ : tsupport φ.test.val ⊆ ball (1 : G) θ)
    (ht : 3*θ ≤ 2) {g : G} (hg : g ∈ closedBall (1 : G) (2*θ)) :
    ∃ ζ : Test e (ball (1 : G) 2), Probe μ θ ζ ∧ ∀ x, ζ.val x = φ.test.val (g⁻¹*x) := by
  let f := fun x => φ.test.val (g⁻¹*x)
  have sup : tsupport f ⊆ ball (1 : G) (3*θ) := by
    intro x hx
    have mem : g⁻¹*x ∈ ball (1 : G) θ :=
      hφ (tsupport_comp_subset_preimage φ.test.val (continuous_const.mul continuous_id) hx)
    have d := mem_ball.mp mem
    rw [← dist_mul_left g,mul_inv_cancel_left,mul_one] at d
    exact mem_ball.mpr ((dist_triangle x g 1).trans_lt (by linarith [mem_closedBall.mp hg]))
  have cp : HasCompactSupport f := (compact_ball_one D (3*θ)).of_isClosed_subset
    (isClosed_tsupport f) (sup.trans ball_subset_closedBall)
  have sm : smooth e f := (stratifiedLaw H).translate (test_smooth φ.test) g⁻¹
  refine ⟨⟨f,sm,cp,sup.trans (ball_subset_ball ht)⟩,⟨fun x => φ.nonneg (g⁻¹*x),?_,sup⟩,fun x => rfl⟩
  exact (integral_mul_left_eq_self φ.test.val g⁻¹).trans φ.mass

omit [SecondCountableTopology G] in
include H in
theorem probe_lip {n : ℕ} (p : polys L n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∀ ζ : Test e (ball (1 : G) 2), Probe μ θ ζ →
        ‖moment μ p ζ - p.val (e.exp.symm 1)‖ ≤ C * θ := by
  let f := p.val ∘ e.exp.symm
  have lip : LocallyLipschitz f := ((show Poly n p.val from p.property).smooth.of_le
    (m := 1) (by simp)).locallyLipschitz.comp H.log_local
  obtain ⟨C,hC⟩ := lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact_ball_one D 2)
  refine ⟨C*3,by positivity,fun θ hθ ht ζ h => ?_⟩
  have iz := (test_cont ζ).integrable_of_hasCompactSupport (μ := μ) (test_compact ζ)
  have eq : moment μ p ζ - f 1 = ∫ x, ζ.val x • (f x - f 1) ∂μ := by
    have ig : Integrable (fun x => ζ.val x • f x) μ := ((test_cont ζ).smul lip.continuous).integrable_of_hasCompactSupport
      (μ := μ) (test_compact ζ).smul_right
    simp only [smul_sub]
    rw [integral_sub ig (iz.smul_const (f 1)),integral_smul_const,h.mass,one_smul]
    rfl
  change ‖moment μ p ζ - f 1‖ ≤ _
  rw [eq]
  refine (norm_integral_le_of_norm_le (iz.mul_const ((C : ℝ)*3*θ)) ?_).trans ?_
  · filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (h.nonneg x)]
    by_cases hx : x ∈ tsupport ζ.val
    · have a := h.support hx
      rw [← dist_eq_norm_sub,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hC.dist_le_mul x (ball_subset_closedBall
        (ball_subset_ball ht a)) 1 (mem_closedBall_self (by norm_num))).trans
        (mul_le_mul_of_nonneg_left (mem_ball.mp a).le C.coe_nonneg)) (h.nonneg x)
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
  · rw [integral_mul_const,h.mass,one_mul]

omit [SecondCountableTopology G] in
include H in
theorem probe_moments (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∀ ζ η : Test e (ball (1 : G) 2), Probe μ θ ζ → Probe μ θ η →
        ‖moments μ e _ n (ζ - η)‖ ≤ C * θ := by
  let b := Module.finBasis ℝ (polys L n)
  choose C hc h using fun d => probe_lip H μ (b d)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun d _ => hc d)
  refine ⟨(∑ d, C d) + ∑ d, C d,add_nonneg hn hn,fun θ hθ ht ζ η hz he => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg hn hn) hθ.le)).mpr
  intro d
  change ‖moment μ (b d) (ζ - η)‖ ≤ _
  rw [map_sub,add_mul]
  have k := mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ d)) hθ.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((b d).val (e.exp.symm 1)) _).trans ?_
  rw [norm_sub_rev ((b d).val _)]
  exact add_le_add ((h d θ hθ ht ζ hz).trans k) ((h d θ hθ ht η he).trans k)

end QINilpotent.PaperII.Decay

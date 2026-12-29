module

public import QINilpotent.PaperII.ShortDifference.Plane

/-! Local integrability suffices both to identify the densities and to differentiate convolution by compactly supported tests. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Graph Stratified PlaneCR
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

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsTopologicalGroup G]
    [IsIsometricSMul G G] [IsHaarMeasure μ] in
theorem local_vanish (D : Dilations G) (l : LocallyIntegrable m μ)
    (h : ∀ φ : Kernel e, (∫ x, φ.val x • m x ∂μ) = 0) : ∀ᵐ x ∂μ, m x = 0 := by
  have b (n : ℕ) : ∀ᵐ x ∂μ, x ∈ ball (1:G) (n:ℝ) → m x = 0 := by
    let W := ball (1:G) (n:ℝ)
    have t : IntegrableOn m W μ :=
      (l.integrableOn_isCompact (compact_ball_one D _)).mono_set ball_subset_closedBall
    have q : ∀ φ : Test e W, (∫ x, φ.val x • m x ∂μ.restrict W) = 0 := by
      intro φ
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
      · exact h ⟨_,test_smooth φ,test_compact φ,subset_univ _⟩
      have z : φ.val x = 0 := by
        by_contra v
        exact hx (test_support φ (subset_tsupport _ v))
      rw [z,zero_smul]
    apply (ae_restrict_iff' measurableSet_ball).mp
    filter_upwards [PlaneCR.vanish isOpen_ball t q,ae_restrict_mem
      (show MeasurableSet W from measurableSet_ball)] with x a g using a g
  filter_upwards [ae_all_iff.mpr b] with x a
  obtain ⟨n,t⟩ := exists_nat_gt (dist x 1)
  exact a n (mem_ball.mpr t)

omit [SecondCountableTopology G] in
theorem local_pair_deriv (H : Stratified e D i c) (p : Flat e i T)
    (φ : Kernel e) (l : LocallyIntegrable m μ) (z : ℂ) :
    ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (pair μ e i T φ.val m) B z ∧ ∀ u,
      B u = -(∫ x, field e (i (T u)) (slide e i T φ.val z) x • m x ∂μ) := by
  let R := ‖z‖+1
  let K := Function.uncurry (Graph.sheet e i T) '' (tsupport φ.val ×ˢ closedBall (0:ℂ) R)
  have cp : IsCompact K :=
    ((test_compact φ).isCompact.prod (isCompact_closedBall _ _)).image (action_cont e i T)
  have v : z ∈ ball 0 R := mem_ball.mpr (by rw [dist_zero_right];exact lt_add_one _)
  have t := (l.integrableOn_isCompact cp).integrable_indicator cp.measurableSet
  obtain ⟨B,h,d⟩ := pair_deriv H p φ t z
  refine ⟨B,h.congr_of_eventuallyEq ?_,fun u => (d u).trans (congrArg Neg.neg ?_)⟩
  · filter_upwards [isOpen_ball.mem_nhds v] with w hw
    apply integral_congr_ae
    filter_upwards with x
    by_cases b : φ.val x = 0
    · rw [b,zero_smul,zero_smul]
    rw [Set.indicator_of_mem (show Graph.sheet e i T x w ∈ K from
      ⟨(x,w),⟨subset_tsupport _ b,ball_subset_closedBall hw⟩,rfl⟩)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases b : field e (i (T u)) (slide e i T φ.val z) x = 0
  · rw [b,zero_smul,zero_smul]
  have a := field_support H.smooth (slide_smooth H.smooth (test_smooth φ) i T z)
    (i (T u)) (subset_tsupport _ b)
  have g := tsupport_comp_subset_preimage φ.val
    (f := fun x => Graph.sheet e i T x (-z)) (continuous_id.mul continuous_const) a
  have r : x ∈ K := ⟨(Graph.sheet e i T x (-z),z),⟨g,ball_subset_closedBall v⟩,by
    simp only [Function.uncurry_apply_pair,PlaneCR.add p H.smooth,neg_add_cancel,PlaneCR.zero]⟩
  rw [Set.indicator_of_mem r]

end QINilpotent.PaperII.Short

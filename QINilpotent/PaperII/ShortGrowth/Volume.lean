module

public import QINilpotent.PaperII.ShortDifference.Equation

/-! Lebesgue measure in exponential coordinates gives the precise homogeneous exponent and a global bound on the signed Jacobian. -/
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

omit [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ V] in
theorem volume_image (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    {A : G →* G} (t : Continuous A) (s : Set G) :
    μ.real (A '' s) = |(e.logHom e A t).det| * μ.real s := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  have h := addHaar_image_continuousLinearMap (μ.map e.exp.symm) (e.logHom e A t) (e.exp.symm '' s)
  have eq : e.logHom e A t '' (e.exp.symm '' s) = e.exp.symm '' (A '' s) := by
    rw [Set.image_image,Set.image_image]
    simp only [e.logHom_apply,e.exp.apply_symm_apply]
  rw [eq,e.exp.symm.measurableEmbedding.map_apply,e.exp.symm.measurableEmbedding.map_apply,
    Set.preimage_image_eq _ e.exp.symm.injective,Set.preimage_image_eq _ e.exp.symm.injective] at h
  rw [Measure.real_def,h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),Measure.real_def]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ V] in
theorem volume_ball (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    {R : ℝ} (p : 0 < R) :
    μ.real (closedBall 1 R) = R ^ H.dimension * μ.real (closedBall 1 1) := by
  have a : (D.δ R).toMonoidHom '' closedBall 1 1 = closedBall 1 R := by
    ext x
    obtain ⟨y,rfl⟩ := (D.δ R).surjective x
    change D.δ R y ∈ D.δ R '' closedBall 1 1 ↔ _
    rw [(D.δ R).injective.mem_set_image,mem_closedBall,mem_closedBall]
    have b := D.scale p y 1
    rw [map_one] at b
    rw [b,mul_le_iff_le_one_right p]
  have h := volume_image H μ (A := (D.δ R).toMonoidHom) (D.continuous p) (closedBall 1 1)
  rw [a] at h
  have b := H.det_dilation p
  rw [Dilations.linear,dite_eq_left p] at b
  rwa [b,abs_of_pos (pow_pos p _)] at h

omit [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem signed_global (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LipschitzWith K F) (x : G) : |signed e D F x| ≤ ((K:ℝ)+1)^H.dimension := by
  by_cases q : pansuAt D F x
  · obtain ⟨A,h,t⟩ := q
    have lip : LipschitzWith K A := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      apply le_of_tendsto_of_tendsto ((h u).dist (h v)) tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (rescale_lip D l x (show 0 < r from hr)).dist_le_mul u v
    have s : A '' closedBall 1 1 ⊆ closedBall 1 ((K:ℝ)+1) := by
      rintro _ ⟨y,m,rfl⟩
      rw [mem_closedBall,← map_one A]
      exact (lip.dist_le_mul _ _).trans ((mul_le_of_le_one_right (coe_nonneg K)
        (mem_closedBall.mp m)).trans (le_add_of_nonneg_right zero_le_one))
    have z := measureReal_mono (μ := μ) s ((compact_ball_one D _).measure_lt_top.ne)
    have a : 0 < μ.real (closedBall 1 1) := ENNReal.toReal_pos
      (measure_closedBall_pos μ (1:G) zero_lt_one).ne' ((compact_ball_one D _).measure_lt_top.ne)
    rw [volume_image H μ t,volume_ball H μ (by positivity : 0 < (K:ℝ)+1)] at z
    rw [signed,h.pansu_eq t]
    exact le_of_mul_le_mul_right z a
  rw [signed,pansu_zero e q]
  change |LinearMap.det (0 : L →ₗ[ℝ] L)| ≤ _
  by_cases d : Subsingleton L
  · rw [Subsingleton.elim (0 : L →ₗ[ℝ] L) (LinearMap.id : L →ₗ[ℝ] L),LinearMap.det_id,abs_one]
    exact one_le_pow₀ (by simp)
  have := not_subsingleton_iff_nontrivial.mp d
  rw [LinearMap.det_zero,zero_pow (Module.finrank_pos.ne' : finrank ℝ L ≠ 0),abs_zero]
  positivity

end QINilpotent.PaperII.Short

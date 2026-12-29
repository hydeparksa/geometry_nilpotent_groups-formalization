module

public import QINilpotent.PaperII.Energy.Class

/-! Average over all possible centres of a translated and dilated ball.
The inner variable stays on a fixed ball, so no Jacobian occurs. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] (D : Dilations G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {f : G → ℝ} {r s t R u : ℝ}

omit [SecondCountableTopology G] [IsTopologicalGroup G] [BorelSpace G] in
include D in
theorem finite_ball (r : ℝ) : μ (ball (1 : G) r) ≠ ⊤ :=
  ((measure_mono ball_subset_closedBall).trans_lt
    (compact_ball_one D r).measure_lt_top).ne

omit [SecondCountableTopology G] [IsTopologicalGroup G] [BorelSpace G] in
include D in
theorem volume_pos (hr : 0 < r) : 0 < μ.real (ball (1 : G) r) :=
  ENNReal.toReal_pos (measure_ball_pos μ 1 hr).ne' (finite_ball D μ r)

noncomputable def sample (f : G → ℝ) (r R : ℝ) (y : G) :=
  ∫ x in ball (1 : G) R, f (y * D.δ r x) ∂μ

theorem sample_product (hf : LocalField μ f) (hr : 0 < r) (u R : ℝ) :
    Integrable (Function.uncurry (fun y x => f (y * D.δ r x)))
      ((μ.restrict (ball (1 : G) u)).prod (μ.restrict (ball (1 : G) R))) := by
  let m (z : G × G) := z.1 * D.δ r z.2
  have hc : Continuous m := continuous_fst.mul ((D.continuous hr).comp continuous_snd)
  have hq : QuasiMeasurePreserving m (μ.prod μ) μ :=
    (quasiMeasurePreserving_mul μ μ).comp
      ((MeasureTheory.QuasiMeasurePreserving.id μ).prodMap (quasi_delta D μ hr))
  have a : LocalField (μ.prod μ) (f ∘ m) := by
    refine ⟨hf.measurable.comp_quasiMeasurePreserving hq,fun s hs => ?_⟩
    obtain ⟨C,hC⟩ := hf.bound _ (hs.image hc)
    exact ⟨C,fun x hx => hC _ (mem_image_of_mem m hx)⟩
  rw [Measure.prod_restrict]
  exact (a.integrable.integrableOn_isCompact
    ((compact_ball_one D u).prod (compact_ball_one D R))).mono_set
    (prod_mono ball_subset_closedBall ball_subset_closedBall)

theorem sample_integrable (hf : LocalField μ f) (hr : 0 < r) (u R : ℝ) :
    IntegrableOn (sample D μ f r R) (ball (1 : G) u) μ :=
  (sample_product D μ hf hr u R).integral_prod_left

variable [IsIsometricSMul G G]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] in
theorem travel (hr : 0 < r) {x : G} (hx : x ∈ ball (1 : G) R) (y : G) :
    dist (y * D.δ r x) y < r * R := by
  rw [show dist (y * D.δ r x) y = dist (D.δ r x) 1 from by
    simpa only [mul_one] using dist_mul_left y (D.δ r x) 1]
  simpa only [mul_one,dist_mul_left,map_one] using
    (D.scale hr x 1).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hx) hr)

variable [IsMulRightInvariant μ]

theorem sample_upper (hf : LocalField μ f) (hn : ∀ x, 0 ≤ f x)
    (hr : 0 < r) (ht : u + r * R ≤ t) :
    (∫ y in ball (1 : G) u, sample D μ f r R y ∂μ) ≤
      μ.real (ball (1 : G) R) * ∫ z in ball (1 : G) t, f z ∂μ := by
  have int := sample_product D μ hf hr u R
  unfold sample
  rw [integral_integral_swap int,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on int.integral_prod_right
    (integrableOn_const (finite_ball D μ _)) measurableSet_ball ?_
  intro x hx
  rw [← (measurePreserving_mul_right μ (D.δ r x)).setIntegral_image_emb
    (MeasurableEquiv.mulRight (D.δ r x)).measurableEmbedding f]
  refine integral_mono_measure (restrict_mono ?_ le_rfl) (Eventually.of_forall hn)
    ((hf.integrable.integrableOn_isCompact (compact_ball_one D t)).mono_set ball_subset_closedBall)
  rintro _ ⟨y,hy,rfl⟩
  apply mem_ball.mpr
  rw [add_comm] at ht
  exact (dist_triangle _ y 1).trans_lt
    ((add_lt_add (travel D hr hx y) (mem_ball.mp hy)).trans_le ht)

theorem sample_lower (hf : LocalField μ f) (hn : ∀ x, 0 ≤ f x)
    (hr : 0 < r) (hs : s + r * R ≤ u) :
    (μ.real (ball (1 : G) R) * ∫ z in ball (1 : G) s, f z ∂μ) ≤
      ∫ y in ball (1 : G) u, sample D μ f r R y ∂μ := by
  have int := sample_product D μ hf hr u R
  unfold sample
  rw [integral_integral_swap int,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const (finite_ball D μ _))
    int.integral_prod_right measurableSet_ball ?_
  intro x hx
  rw [← (measurePreserving_mul_right μ (D.δ r x)).setIntegral_image_emb
    (MeasurableEquiv.mulRight (D.δ r x)).measurableEmbedding f]
  refine integral_mono_measure (restrict_mono ?_ le_rfl) (Eventually.of_forall hn)
    ((hf.integrable.integrableOn_isCompact ((compact_ball_one D u).image
      (continuous_id.mul (continuous_const (y := D.δ r x))))).mono_set
        (image_mono ball_subset_closedBall))
  intro z hz
  refine ⟨z * (D.δ r x)⁻¹,mem_ball.mpr ?_,inv_mul_cancel_right _ _⟩
  have d := travel D hr hx (z * (D.δ r x)⁻¹)
  rw [inv_mul_cancel_right,dist_comm] at d
  rw [add_comm] at hs
  exact (dist_triangle _ z _).trans_lt ((add_lt_add d (mem_ball.mp hz)).trans_le hs)

end QINilpotent.PaperII.Energy

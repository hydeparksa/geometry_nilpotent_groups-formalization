module

public import QINilpotent.PaperII.Energy.Reduction

/-! A field along a translate of a line is jointly integrable on
compact sets. In the bound the starting point ranges over a ball,
and the field is integrated over a fixed enlargement. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] (D : Dilations G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {f : G → ℝ} {r s t R u : ℝ}

omit [LocallyCompactSpace G] in
theorem quasi_curve {l : ℝ → G} (hl : Continuous l) [SFinite μ] :
    QuasiMeasurePreserving (fun z : G × ℝ => z.1 * l z.2) (μ.prod volume) μ := by
  let m (z : G × ℝ) := z.1 * l z.2
  have hm : Measurable m := measurable_fst.mul (hl.measurable.comp measurable_snd)
  refine ⟨hm.aemeasurable, AbsolutelyContinuous.mk fun s ms hs => ?_⟩
  rw [Measure.map_apply hm ms]
  have h : ∀ᵐ g ∂μ, g ∉ s := by simpa [ae_iff] using hs
  have z : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), m p ∉ s :=
    (ae_prod_iff_ae_ae (ms.compl.preimage hm)).mpr (parallel_ae hl.measurable h)
  simpa only [ae_iff,not_not] using! z

include D in
theorem curve_integrable (hf : LocalField μ f) {l : ℝ → G} (hl : Continuous l) (s : ℝ) :
    Integrable (fun z : G × ℝ => f (z.1 * l z.2))
      ((μ.restrict (ball (1 : G) s)).prod (volume.restrict (Ioc 0 1))) := by
  let m (z : G × ℝ) := z.1 * l z.2
  have hc : Continuous m := continuous_fst.mul (hl.comp continuous_snd)
  have a : LocalField (μ.prod volume) (f ∘ m) := by
    refine ⟨hf.measurable.comp_quasiMeasurePreserving (quasi_curve μ hl),fun u hu => ?_⟩
    obtain ⟨C,hC⟩ := hf.bound _ (hu.image hc)
    exact ⟨C,fun x hx => hC _ (mem_image_of_mem m hx)⟩
  rw [Measure.prod_restrict]
  exact (a.integrable.integrableOn_isCompact
    ((compact_ball_one D s).prod isCompact_Icc)).mono_set
    (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)

variable [IsIsometricSMul G G] [IsMulRightInvariant μ]

omit [SecondCountableTopology G] in
include D in
theorem translated_mass (hf : LocalField μ f) (hn : ∀ x, 0 ≤ f x) {y : G}
    (hy : dist y 1 ≤ R) (ht : s + R ≤ t) :
    (∫ g in ball (1 : G) s, f (g*y) ∂μ) ≤ mass μ f t := by
  rw [← (measurePreserving_mul_right μ y).setIntegral_image_emb
    (MeasurableEquiv.mulRight y).measurableEmbedding f]
  refine integral_mono_measure (restrict_mono ?_ le_rfl) (Eventually.of_forall hn)
    ((hf.integrable.integrableOn_isCompact (compact_ball_one D t)).mono_set ball_subset_closedBall)
  rintro _ ⟨g,hg,rfl⟩
  apply mem_ball.mpr
  have eq : dist (g*y) g = dist y 1 := by simpa using dist_mul_left g y 1
  rw [add_comm] at ht
  exact (dist_triangle _ g _).trans_lt ((add_lt_add_of_le_of_lt (eq.trans_le hy)
    (mem_ball.mp hg)).trans_le ht)

theorem forcing_bound (hf : LocalField μ f) (hn : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C)
    (hr : 0 < r) {y : G} (hy : y ∈ ball (1 : G) R) (ht : s + r*R ≤ t) :
    (∫ g in ball (1 : G) s, C * (f g + f (g * D.δ r y)) ∂μ) ≤
      C * (2 * mass μ f t) := by
  have int : IntegrableOn f (ball (1 : G) s) μ :=
    (hf.integrable.integrableOn_isCompact (compact_ball_one D s)).mono_set ball_subset_closedBall
  have h := hf.precomp (continuous_id.mul (continuous_const (y := D.δ r y)))
    (quasiMeasurePreserving_mul_right μ _)
  have ih : IntegrableOn (fun g => f (g * D.δ r y)) (ball (1 : G) s) μ :=
    (h.integrable.integrableOn_isCompact (compact_ball_one D s)).mono_set ball_subset_closedBall
  rw [integral_const_mul,integral_add int ih,two_mul]
  have sub : s ≤ t := (le_add_of_nonneg_right
    (mul_nonneg hr.le (dist_nonneg.trans (mem_ball.mp hy).le))).trans ht
  have d : dist (D.δ r y) 1 ≤ r*R := by
    simpa only [map_one] using (D.scale hr y 1).trans_le
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hr.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (mass_mono D μ hf hn sub)
    (translated_mass D μ hf hn d ht)) hc

end QINilpotent.PaperII.Energy

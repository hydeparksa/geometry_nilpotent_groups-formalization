module

public import QINilpotent.PaperII.Mean.Weights

/-! Local L¹ convergence of all continuous pullback coefficients whose
output weight is at least the input weight. In the case of strict
inequality the graded evaluation vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier

variable {G L V Z : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    {P : G × G × (L →L[ℝ] L) → Z} {a b : ℕ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] {S : Set G}

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] [NormedSpace ℝ Z] in
theorem smoothValue_cont (cp : Continuous P) (cf : Continuous F) (hr : 0 < r) :
    Continuous (smoothValue e P (φ.mean H F r)) := by
  have sm := φ.smooth_at_scale H cf hr
  exact cp.comp (continuous_id.prodMk
    (sm.continuous.prodMk (sm.smooth_jacobian H.smooth).continuous))

omit [NormedSpace ℝ Z] in
include H in
theorem graded_measurable (μ : Measure G) [IsHaarMeasure μ]
    (cp : Continuous P) (hf : LocallyLipschitz F) :
    AEStronglyMeasurable (gradedValue e D P F) μ :=
  cp.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
    (hf.continuous.aestronglyMeasurable.prodMk (H.pansu_measurable μ hf)))

variable (hp : pullbackWeight e D a b P) (hle : a ≤ b) (cp : Continuous P)
    (hf : LocallyLipschitz F) (hs : IsCompact S)
include hp hle cp hf hs

omit [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem compact_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, (∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖smoothValue e P (φ.mean H F r) x‖ ≤ B) ∧ (pansuAt D F x → ‖gradedValue e D P F x‖ ≤ B) := by
  obtain ⟨B,hB,bd⟩ := φ.weighted_bound H hp
    (fun _ h => h.exists_bound_of_continuousOn cp.continuousOn) hf hs
  have est (x : G) (hx : x ∈ S) (r : ℝ) (hr : 0 < r) (le : r ≤ 1) :
      ‖smoothValue e P (φ.mean H F r) x‖ ≤ B := by
    refine (bd x hx r hr le).trans (mul_le_of_le_one_left hB.le ?_)
    exact (div_le_one (by positivity)).mpr (pow_le_pow_of_le_one hr.le le hle)
  refine ⟨B,hB,fun x hx => ⟨est x hx,fun h => ?_⟩⟩
  apply le_of_tendsto (φ.weighted_limit H hp hle cp hf h).norm
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using est x hx r hr.1 hr.2.le

theorem integral_limit :
    Tendsto (fun r => ∫ x in S, smoothValue e P (φ.mean H F r) x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, gradedValue e D P F x ∂μ)) := by
  obtain ⟨B,_,bd⟩ := φ.compact_bound H hp hle cp hf hs
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrableOn_const hs.measure_lt_top.ne)
    ((ae_restrict_of_ae (H.ae_pansu μ hf)).mono fun _ h => φ.weighted_limit H hp hle cp hf h)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (φ.smoothValue_cont H cp hf.continuous hr).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact (ae_restrict_mem hs.measurableSet).mono fun x hx => (bd x hx).1 r hr.1 hr.2.le

theorem local_L1 :
    Tendsto (fun r => ∫ x in S, dist (smoothValue e P (φ.mean H F r) x)
      (gradedValue e D P F x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,_,bd⟩ := φ.compact_bound H hp hle cp hf hs
  have full := ae_restrict_of_ae (s := S) (H.ae_pansu μ hf)
  conv => rhs; rw [← integral_zero (μ := μ.restrict S) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B+B) ?_ ?_
    (integrableOn_const hs.measure_lt_top.ne)
    (full.mono fun _ h => tendsto_iff_dist_tendsto_zero.mp (φ.weighted_limit H hp hle cp hf h))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (φ.smoothValue_cont H cp hf.continuous hr).aestronglyMeasurable.dist
      (graded_measurable H μ cp hf).restrict
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    filter_upwards [ae_restrict_mem hs.measurableSet,full] with x hx h
    rw [Real.norm_of_nonneg dist_nonneg]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add
      ((bd x hx).1 r hr.1 hr.2.le) ((bd x hx).2 h))

end Mollifier
end QINilpotent.PaperII

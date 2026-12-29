module

public import QINilpotent.PaperII.Mean.Estimates
public import QINilpotent.PaperII.Differentiation.Tangent

/-! Compact bounds and convergence for the jets of the means of
normalised maps. Pointwise Pansu convergence suffices by the integral
estimate. No derivatives of the input maps occur. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open Profile

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T] {J : (ℝ × L → L) → ℝ × L → T}

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] in
theorem continuous_rescale (D : Dilations G) (hf : Continuous F) (x : G) (hr : 0 < r) :
    Continuous (PaperII.rescale D F x r) :=
  (D.symm_continuous hr).comp (continuous_const.mul
    (hf.comp (continuous_const.mul (D.continuous hr))))

theorem jet_bound (hj : IsJet (ℝ × L) L J) (hf : LocallyLipschitz F)
    {U : Set (ℝ × L)} (hu : IsCompact U) {S : Set G} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ p ∈ U,
      ‖J (φ.centred H (PaperII.rescale D F x r)) p‖ ≤ B := by
  obtain ⟨K,hK,hw⟩ := φ.exists_window H hu
  obtain ⟨R,bd⟩ := compact_rescale_bound D hf hs hK
  obtain ⟨B,_,hB,_,est⟩ := φ.jet_estimates H hj hw hK hu (compact_ball_one D R)
  exact ⟨B,hB,fun x hx r hr le p hp =>
    (est p hp _ (continuous_rescale D hf.continuous x hr) (bd x hx r hr le)).1⟩

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem log_error_zero (e : ExpChart G L) (μ : Measure G) [IsHaarMeasure μ]
    {K A : Set G} (hK : IsCompact K) (hA : IsCompact A) {R : ℝ → G → G} {a : G → G}
    (ca : Continuous a) (ha : MapsTo a K A) (cr : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (R r))
    (hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), MapsTo (R r) K A)
    (lim : ∀ y, Tendsto (fun r => R r y) (𝓝[>] 0) (𝓝 (a y))) :
    Tendsto (fun r => ∫ y in K, dist (e.exp.symm (R r y)) (e.exp.symm (a y)) ∂μ) (𝓝[>] 0)
      (𝓝 0) := by
  have c := e.exp.symm.continuous
  obtain ⟨M,bd⟩ := hA.exists_bound_of_continuousOn c.continuousOn
  have int : IntegrableOn (fun _ => M+M) K μ := integrableOn_const hK.measure_lt_top.ne
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict K)
    (F := fun r y => dist (e.exp.symm (R r y)) (e.exp.symm (a y))) (f := fun _ => 0)
    (fun _ => M+M)
    (cr.mono fun _ h => (((c.comp h).dist (c.comp ca)).continuousOn.integrableOn_compact
      hK).aestronglyMeasurable) (hr.mono fun r mr =>
        (ae_restrict_mem hK.measurableSet).mono fun y hy => by
          rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
          exact (norm_sub_le _ _).trans (add_le_add (bd _ (mr hy)) (bd _ (ha hy))))
    int (ae_of_all _ fun y => tendsto_iff_dist_tendsto_zero.mp ((c.tendsto _).comp (lim y)))
  simpa only [integral_zero] using h

theorem jet_limit (hj : IsJet (ℝ × L) L J) (hf : LocallyLipschitz F)
    {x : G} {A : G → G} (lim : limitAt D F x A) (p : ℝ × L) :
    Tendsto (fun r => J (φ.centred H (PaperII.rescale D F x r)) p) (𝓝[>] 0)
      (𝓝 (J (φ.centred H A) p)) := by
  obtain ⟨_,lip⟩ := lim.tangent.exists_lip hf
  obtain ⟨K,hK,hw⟩ := φ.exists_window H (isCompact_singleton (x := p))
  obtain ⟨R,bd⟩ := compact_rescale_bound D hf (isCompact_singleton (x := x)) hK
  have cr : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (PaperII.rescale D F x r) :=
    eventually_mem_nhdsWithin.mono fun _ hr => continuous_rescale D hf.continuous x hr
  have mr : ∀ᶠ r in 𝓝[>] (0 : ℝ), MapsTo (PaperII.rescale D F x r) K (closedBall 1 R) :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun r hr => bd x rfl r hr.1 hr.2.le
  have ma : MapsTo A K (closedBall 1 R) := fun y hy =>
    isClosed_closedBall.mem_of_tendsto (lim y) (mr.mono fun _ h => h hy)
  have hc := compact_ball_one D R
  have h := log_error_zero e μ hK hc lip.continuous ma cr mr lim
  obtain ⟨_,C,_,_,est⟩ := φ.jet_estimates H hj hw hK isCompact_singleton hc
  rw [tendsto_iff_dist_tendsto_zero]
  have zero := h.const_mul C
  rw [mul_zero] at zero
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ((cr.and mr).mono
    fun _ hg => (est p rfl _ hg.1 hg.2).2 A lip.continuous ma) zero

end Mollifier
end QINilpotent.PaperII

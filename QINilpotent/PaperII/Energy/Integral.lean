module

public import QINilpotent.PaperII.Energy.Class
public import QINilpotent.PaperII.Energy.Flat

/-! Squared energy and its zero set. We use the operator norm in the
given norm on the first stratum. A change to a Euclidean matrix norm
only affects constants. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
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
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}

noncomputable def gradient (F : G → G) (x : G) : V →L[ℝ] V :=
  (H.pansuBlock F x).toContinuousLinearMap - ContinuousLinearMap.id ℝ V

noncomputable def energy (F : G → G) (r : ℝ) :=
  ∫ x in ball (1 : G) r, ‖gradient H F x‖^2 ∂μ

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
theorem gradient_zero (x : G) :
    gradient H F x = 0 ↔ H.pansuBlock F x = LinearMap.id := by
  rw [gradient,sub_eq_zero]
  exact ⟨fun h => LinearMap.ext fun v => DFunLike.congr_fun h v,
    fun h => ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v⟩

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem gradient_zoom (B : G ≃ G) (hr : 0 < r) (x : G) :
    gradient H (zoom D B r) x = gradient H B (D.δ r x) := by
  rw [gradient,gradient,Stratified.pansuBlock,Stratified.pansuBlock,zoom_pansu H B hr]

theorem gradient_field (hf : LocallyLipschitz F) : LocalField μ (gradient H F) := by
  let f (a : L →L[ℝ] L) := H.first.toContinuousLinearMap.comp (a.comp i.toContinuousLinearMap) -
    ContinuousLinearMap.id ℝ V
  exact (H.pansu_field μ hf).postcomp (P := f) (by unfold f; fun_prop)

theorem integrable_sq (hf : LocallyLipschitz F) (r : ℝ) :
    IntegrableOn (fun x => ‖gradient H F x‖^2) (ball (1 : G) r) μ := by
  have a := (gradient_field H μ hf).postcomp
    (P := fun v : V →L[ℝ] V => ‖v‖^2) (by fun_prop)
  exact (a.integrable.integrableOn_isCompact (compact_ball_one D r)).mono_set
    ball_subset_closedBall

omit [IsHaarMeasure μ] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ L] in
theorem energy_nonneg (F : G → G) (r : ℝ) : 0 ≤ energy H μ F r :=
  MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

theorem energy_zero (hf : LocallyLipschitz F) (h : energy H μ F r = 0) :
    ∀ᵐ x ∂μ, x ∈ ball (1 : G) r → H.pansuBlock F x = LinearMap.id := by
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_sq H μ hf r)).mp h
  rw [← ae_restrict_iff' measurableSet_ball]
  filter_upwards [z] with x hx
  exact (gradient_zero H x).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

theorem translation_of_zero_tail (hf : LipschitzWith K B)
    (h : ∀ᶠ r in atTop, energy H μ (zoom D B r) 1 = 0) : ∃ z, ∀ x, B x = z * x := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0 : ℝ)))
  have a (n : ℕ) : ∀ᵐ x ∂μ, dist x 1 < (n : ℝ) → H.pansuBlock B x = LinearMap.id := by
    let r := max R (n : ℝ)
    obtain ⟨z,hr⟩ := hR r (le_max_left _ _)
    have small := energy_zero H μ (zoom_lip D hf hr).locallyLipschitz z
    filter_upwards [(quasi_delta D μ (inv_pos.mpr hr)).ae small] with x hx
    have d := D.scale hr (D.δ r⁻¹ x) 1
    rw [H.generates.inverse hr,map_one] at d
    intro hn
    have hx' : D.δ r⁻¹ x ∈ ball (1 : G) 1 := by
      rw [mem_ball,← mul_lt_mul_iff_right₀ hr,mul_one,← d]
      exact hn.trans_le (le_max_right _ _)
    have g := (gradient_zero H _).mpr (hx hx')
    rwa [gradient_zoom H B hr,H.generates.inverse hr,gradient_zero] at g
  apply translation_of_identity H μ hf
  filter_upwards [ae_all_iff.mpr a] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 1)
  exact hx _ hn

end QINilpotent.PaperII.Energy

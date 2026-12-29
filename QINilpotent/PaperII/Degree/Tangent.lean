module

public import QINilpotent.PaperII.Degree.Rescaling

/-! Identify the degree at every Pansu point of a bilipschitz map.
The inverse Lipschitz bound keeps the inverse images in a common
ball at every scale. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : NNReal} {x : G}

include H in
theorem signed_tangent (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    {A : G →* G} (h : limitAt D B x A) (η : Kernel e) :
    signedIntegral μ e D B η = signedIntegral μ e D A η := by
  let P (r : ℝ) := PaperII.rescale D B x r
  let l := 𝓝[>] (0 : ℝ)
  have lim (y : G) : Tendsto (Function.uncurry P) (l ×ˢ 𝓝 y) (𝓝 (A y)) :=
    rescale_variable_local hf.locallyLipschitz tendsto_fst ((h y).comp tendsto_fst) tendsto_snd
  obtain ⟨R,bd⟩ := (test_compact η).isCompact.isBounded.subset_closedBall 1
  let S := closedBall (1 : G) (J*R)
  have sub : A ⁻¹' tsupport η.val ⊆ S := by
    intro u hu
    have d := h.lower hi u 1
    rw [map_one] at d
    exact mem_closedBall.mpr (d.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp (bd hu))
      (NNReal.coe_nonneg _)))
  have ub : ∀ᶠ r in l, P r ⁻¹' tsupport η.val ⊆ S := by
    filter_upwards [self_mem_nhdsWithin] with r hr u hu
    have d := (rescale_lip D hi (B x) (show 0 < r from hr)).dist_le_mul (P r u) 1
    rw [rescale_one,show PaperII.rescale D B.symm (B x) r (P r u) = u from rescale_inv _ _ _ _ _] at d
    exact mem_closedBall.mpr (d.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp (bd hu))
      (NNReal.coe_nonneg _)))
  have lip : ∀ᶠ r in l, LocallyLipschitz (P r) :=
    eventually_mem_nhdsWithin.mono fun _ hr => (rescale_lip D hf x hr).locallyLipschitz
  obtain ⟨_,ha⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have eq := signed_limit H μ ha.locallyLipschitz lip lim η (compact_ball_one D _) sub ub
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and eq).exists
  have hp (s : Set G) (hs : IsCompact s) : IsCompact (B ⁻¹' s) := by
    rw [← B.image_symm_eq_preimage]
    exact hs.image hi.continuous
  exact (signed_rescale H μ hf.locallyLipschitz hp x hr η).symm.trans he

include H in
theorem tangent_degree (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hx : pansuAt D B x) :
    signed e D B x ≠ 0 ∧ hasDegree μ e D B (signed e D B x / |signed e D B x|) := by
  obtain ⟨A,h,ha⟩ := hx
  obtain ⟨_,lip⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have bij := h.bijective hf hi
  rw [signed,h.pansu_eq ha]
  refine ⟨det_ne e ha bij,fun η => ?_⟩
  rw [signed_tangent H μ hf hi h η]
  exact degree_linear H μ lip bij η

include H in
theorem degree_sign (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    hasDegree μ e D B 1 ∨ hasDegree μ e D B (-1) := by
  obtain ⟨x,hx⟩ := (H.ae_pansu μ hf.locallyLipschitz).exists
  obtain ⟨ne,d⟩ := tangent_degree H μ hf hi hx
  rcases ne.lt_or_gt with h|h
  · rw [abs_of_neg h,div_neg,div_self ne] at d
    exact Or.inr d
  · rw [abs_of_pos h,div_self ne] at d
    exact Or.inl d

end QINilpotent.PaperII.Degree

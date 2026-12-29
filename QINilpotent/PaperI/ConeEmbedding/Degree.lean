module

public import QINilpotent.PaperI.ConeEmbedding.Tangent

/-! Computing the signed integral of a bilipschitz embedding at a single point of differentiation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology MeasureTheory Measure Metric PaperII.Degree PaperII.Weak
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {x : G} {A F : G → G} {K J : ℝ≥0}
    (hf : LipschitzWith K F) (hi : AntilipschitzWith J F)
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [SecondCountableTopology G]

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] in
theorem proper (D : Dilations G) : ProperSpace G := by
  refine ⟨fun x r => (compact_ball_one D (r + dist x 1)).of_isClosed_subset isClosed_closedBall ?_⟩
  intro y hy
  exact mem_closedBall.mpr ((dist_triangle _ x _).trans (add_le_add (mem_closedBall.mp hy) le_rfl))

include hf hi H

theorem signed_embedding {A : G →* G} (h : limitAt D F x A) (η : Kernel e) :
    signedIntegral μ e D F η = signedIntegral μ e D A η := by
  let _ := proper D
  let P (r : ℝ) := PaperII.rescale D F x r
  let l := 𝓝[>] (0 : ℝ)
  have lim (y : G) : Tendsto (Function.uncurry P) (l ×ˢ 𝓝 y) (𝓝 (A y)) :=
    rescale_variable_local hf.locallyLipschitz tendsto_fst ((h y).comp tendsto_fst) tendsto_snd
  obtain ⟨R,bd⟩ := (test_compact η).isCompact.isBounded.subset_closedBall 1
  let S := closedBall (1 : G) (J*R)
  have sub (B : G → G) (bound : AntilipschitzWith J B) (one : B 1 = 1) :
      B ⁻¹' tsupport η.val ⊆ S := by
    intro u hu
    have d := bound.le_mul_dist u 1
    rw [one] at d
    exact mem_closedBall.mpr (d.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp (bd hu))
      J.coe_nonneg))
  have ub : ∀ᶠ r in l, P r ⁻¹' tsupport η.val ⊆ S := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub _ (rescale_lower hi D x hr) (rescale_one _ _ _ _)
  have lip : ∀ᶠ r in l, LocallyLipschitz (P r) :=
    eventually_mem_nhdsWithin.mono fun _ hr => (rescale_lip D hf x hr).locallyLipschitz
  obtain ⟨_,ha⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have eq := signed_limit H μ ha.locallyLipschitz lip lim η (compact_ball_one D _)
    (sub A (tangent_lower hi h) (map_one A)) ub
  obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and eq).exists
  have hp := hi.isClosedEmbedding hf.uniformContinuous
  exact (signed_rescale H μ hf.locallyLipschitz (fun _ hs => hp.isCompact_preimage hs)
    x hr η).symm.trans he

end QINilpotent.PaperI.Geometry

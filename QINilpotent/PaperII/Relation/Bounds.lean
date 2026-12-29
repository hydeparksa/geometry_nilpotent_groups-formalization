module

public import QINilpotent.PaperII.Relation.Approximation

/-! Uniform domination on a compact source set. Only an
essential bound on the scalar is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}

noncomputable def evaluate (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ)
    (χ : G → ℝ) (u : G × ℂ × (L →L[ℝ] L) × (V →L[ℝ] ℝ)) :=
  u.2.1 * C (area (diff i e χ u.1) (u.2.2.2.comp (block H u.2.2.1)))

theorem evaluate_cont (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ) (hχ : smooth e χ) :
    Continuous (evaluate H C χ) := by
  have t : Continuous (diff i e χ) := (hχ.gradient H.smooth).continuous.clm_comp continuous_const
  have b : Continuous (block H) := by unfold block; fun_prop
  exact continuous_snd.fst.mul (C.continuous.comp (area_cont.comp
    ((t.comp continuous_fst).prodMk (continuous_snd.snd.snd.clm_comp
      (b.comp continuous_snd.snd.fst)))))

open Mollifier
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

theorem sample_bound (φ : Mollifier e μ) (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (C : Form V 2 →L[ℝ] ℂ) (hχ : smooth e χ)
    (hc : HasCompactSupport χ) (ξ : V →L[ℝ] ℝ) (bd : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖a x‖ ≤ R) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(μ.restrict (tsupport χ)),
      ‖sample H B C a χ (smoothValue e (coeff H ξ) (φ.mean H B.symm r)) x‖ ≤ M := by
  obtain ⟨R,ha⟩ := bd
  obtain ⟨N,hn⟩ := (H.pansu_field μ hf.locallyLipschitz).bound _ hc
  obtain ⟨D',_,hd⟩ := φ.compact_bound H (coeff_weight H ξ) le_rfl (coeff_cont H ξ)
    hi.locallyLipschitz (hc.image hf.continuous)
  have s := hc.prod ((isCompact_closedBall (0 : ℂ) R).prod
    ((isCompact_closedBall (0 : L →L[ℝ] L) N).prod (isCompact_closedBall (0 : V →L[ℝ] ℝ) D')))
  obtain ⟨M,hm⟩ := s.exists_bound_of_continuousOn (evaluate_cont H C hχ).continuousOn
  refine ⟨M,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem hc.measurableSet] with x hx m
  exact hm (x,a x,pansu e D B x,smoothValue e (coeff H ξ) (φ.mean H B.symm r) (B x))
    ⟨m,mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr (hn x m),
      mem_closedBall_zero_iff.mpr ((hd _ (mem_image_of_mem B m)).1 r hr.1 hr.2.le)⟩

end QINilpotent.PaperII.Relation

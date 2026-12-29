module

public import QINilpotent.PaperII.Relation.Limit

/-! Pass to the limit on the support of the test. Inserting a
real covector into the relation gives a complex direction along
which the multiplier has zero distributional derivative. -/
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
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

theorem limit_integral (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (h : IsRelation e i C)
    (eig : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A → Eigen C J K A (a x))
    (bd : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖a x‖ ≤ R) (hχ : smooth e χ) (hc : HasCompactSupport χ)
    (ξ : V →L[ℝ] ℝ) :
    (∫ x, a x * C (area (diff i e χ x) ξ) ∂μ) = 0 := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  let f (r : ℝ) := sample H B C a χ (smoothValue e (coeff H ξ) (φ.mean H B.symm r))
  have g (r : ℝ) (hr : 0 < r) : IntegrableOn (f r) (tsupport χ) μ ∧
      (∫ x in tsupport χ, f r x ∂μ) = 0 := by
    have d := φ.smooth_at_scale H hi.continuous hr
    have t := smooth_test H hf h eig hχ hc (compose (coordinate_smooth H ξ) d)
    rw [smooth_coord H ξ d] at t
    exact t
  obtain ⟨M,hm⟩ := sample_bound φ H hf hi C hχ hc ξ bd
  have t : Tendsto (fun r => ∫ x in tsupport χ, f r x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in tsupport χ, a x * C (area (diff i e χ x) ξ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ hm
      (integrableOn_const hc.measure_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (g r hr).1.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (H.ae_block μ hf)] with x hx
    obtain ⟨_,m⟩ := hx
    exact sample_limit φ H hf hi C a χ ξ m
  have off (x : G) (hx : x ∉ tsupport χ) : a x * C (area (diff i e χ x) ξ) = 0 := by
    have v := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e χ) from
      fun t => hx (gradient_support e χ t))
    rw [diff,v,ContinuousLinearMap.zero_comp,area,wedge_zero,map_zero,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
    fun r hr => (g r hr).2.symm))

end QINilpotent.PaperII.Relation

module

public import QINilpotent.PaperII.Mean.Limits
public import QINilpotent.PaperII.Differentiation.Field

/-! Local boundedness and Haar measurability of the full differential,
including at singular points. The smoothed maps on a compact set stay
in a common compact set. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G]

namespace Mollifier

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem normal_cont (hf : Continuous F) (hr : 0 < r) :
    Continuous (φ.normalSpace H F r) := by
  let A := D.linear e r
  let B := D.linear e r⁻¹
  have eq : φ.normalSpace H F r = fun x =>
      B.comp ((jacobian e (φ.mean H F r) x).comp A) := by
    ext x v
    change φ.normalSpace H F r x v = B (jacobian e (φ.mean H F r) x (D.linear e r v))
    rw [← φ.normal_space H hf hr]
    apply e.exp.injective
    simp only [B,D.linear_exp e (inv_pos.mpr hr),D.linear_exp e hr,
      ← H.generates.symm hr,MulEquiv.symm_apply_apply]
  rw [eq]
  exact continuous_const.clm_comp ((((φ.smooth_at_scale H hf hr).smooth_jacobian H.smooth).continuous).clm_comp
    continuous_const)

theorem compact_image (hf : LocallyLipschitz F) {S : Set G} (hs : IsCompact S) :
    ∃ U : Set G, IsCompact U ∧ MapsTo F S U ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → MapsTo (φ.mean H F r) S U := by
  obtain ⟨B,hB,bd⟩ := φ.displacement_bound H hf hs
  obtain ⟨C,hC⟩ := (hs.image hf.continuous).isBounded.subset_closedBall 1
  refine ⟨_,compact_ball_one D (B+C),fun x hx =>
    closedBall_subset_closedBall (le_add_of_nonneg_left hB.le) (hC (mem_image_of_mem F hx)),?_⟩
  intro r hr hr' x hx
  exact mem_closedBall.mpr ((dist_triangle _ (F x) _).trans (add_le_add
    ((bd x hx r hr hr').trans (mul_le_of_le_one_right hB.le hr'))
    (mem_closedBall.mp (hC (mem_image_of_mem F hx)))))

theorem normal_pansu (hf : LocallyLipschitz F) {x : G} (h : pansuAt D F x) :
    Tendsto (fun r => φ.normalSpace H F r x) (𝓝[>] 0) (𝓝 (pansu e D F x)) := by
  obtain ⟨A,lim,ha⟩ := h
  rw [lim.pansu_eq ha]
  exact (φ.normal_limit H hf lim ha).1

end Mollifier

namespace Stratified

include H in
theorem pansu_bound (μ : Measure G) [IsHaarMeasure μ] (hf : LocallyLipschitz F)
    {S : Set G} (hs : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ‖pansu e D F x‖ ≤ B := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  obtain ⟨B,hB,bd⟩ := φ.normal_bound H hf hs
  refine ⟨B,hB,fun x hx => ?_⟩
  by_cases h : pansuAt D F x
  · apply le_of_tendsto (φ.normal_pansu H hf h).norm
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using (bd x hx r hr.1 hr.2.le).1
  · rw [pansu_zero e h,norm_zero]
    exact hB.le

include H in
theorem pansu_measurable [SecondCountableTopology G] [FiniteDimensional ℝ V]
    (μ : Measure G) [IsHaarMeasure μ] (hf : LocallyLipschitz F) :
    AEStronglyMeasurable (pansu e D F) μ := by
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  let t (n : ℕ) := 1 / ((n : ℝ)+1)
  have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => show 0 < t n by
      unfold t; positivity⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => φ.normalSpace H F (t n))
    (fun n => (φ.normal_cont H hf.continuous (by unfold t; positivity)).aestronglyMeasurable)
    ((H.ae_pansu μ hf).mono fun _ h => (φ.normal_pansu H hf h).comp ht)

end Stratified
end QINilpotent.PaperII

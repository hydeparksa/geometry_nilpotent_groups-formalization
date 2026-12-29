module

public import QINilpotent.PaperI.RegularHull.Segment
public import QINilpotent.PaperI.RegularHull.Dominated

/-! Identify the velocity in every finite moment using difference quotients at the origin. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
namespace RegularHull
variable (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    (v : Subdivision H) {m : ℕ} (D : CentralFiltration d m)
variable [FiniteDimensional ℝ L]

omit [IsIsometricSMul H H] [FiniteDimensional ℝ M] [IsTopologicalGroup H]
    [FiniteDimensional ℝ L] in
theorem slope (a : L) (ω : Ω) :
    Tendsto (fun t : ℝ => t⁻¹ • T.log (e.exp (t • a)) ω) (𝓝[≠] 0) (𝓝 (T.jet ω a)) := by
  have h : HasDerivAt (fun t : ℝ => T.log (e.exp (t • a)) ω) (T.jet ω a) 0 :=
    T.at_zero _ _
  simpa only [zero_add,zero_smul,e.zero,T.log_zero,sub_zero] using h.tendsto_slope_zero

omit [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ L] in
theorem jet_moments (a : L) : PolyMoments μ (fun ω => T.jet ω a) := by
  have m := aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
    (f := fun t ω => t⁻¹ • T.log (e.exp (t • a)) ω)
    (fun t => aestronglyMeasurable_const.smul (T.log_ae _)) (ae_of_all _ (T.slope a))
  obtain ⟨A,_,hA⟩ := T.bounded
  exact PolyMoments.of_bound m (A * ‖a‖) (ae_of_all _ fun ω =>
    ((T.jet ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA ω) (norm_nonneg _)))

include D v in
theorem line_bound (a : L) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ω, ‖t⁻¹ • T.log (e.exp (t • a)) ω‖ ≤ B := by
  obtain ⟨C,_,h⟩ := T.local_bound v D
  have lim : Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • a) := continuous_id.smul continuous_const
    have hh := c.tendsto 0
    rw [zero_smul] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  refine ⟨C * ‖a‖,?_⟩
  filter_upwards [lim.eventually (closedBall_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with t ht ht'
  intro ω
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht'
  have hb : ‖t • a‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using ht
  rw [norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left (h ω _ hb) (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq ?_
  rw [norm_smul,← mul_assoc, mul_right_comm,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_comm]

include D v in
theorem line_rate (a : L) :
    Rate μ (fun t : ℝ => T.log (e.exp (t • a))) (fun _ => 0) (fun ω => T.jet ω a) := by
  refine ⟨ae_of_all _ (fun ω => ?_),.const _,?_⟩
  · rw [zero_smul,e.zero,T.log_zero]
  · simp only [sub_zero]
    obtain ⟨A,_,hA⟩ := T.bounded
    exact bounded_dominated μ
      (fun t => (HasMoments.const _).smul (T.log_moments v _).all)
      (T.jet_moments a).all (A * ‖a‖) (fun ω =>
        ((T.jet ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA ω) (norm_nonneg _)))
      (T.line_bound v D a) (T.slope a)

end RegularHull

end QINilpotent.PaperI.Hull

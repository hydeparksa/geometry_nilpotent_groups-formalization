module

public import QINilpotent.PaperI.RegularHull.Logarithm

/-! Translate the differential at the origin along each ray. On unit segments the coefficient of left translation is uniformly bounded. -/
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

include D in
omit [IsIsometricSMul H H] [FiniteDimensional ℝ M] in
theorem line (a : L) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun s : ℝ => T.log (e.exp (s • a)) ω)
      (d.psi (T.log (e.exp (t • a)) ω) (T.jet (T.shift.act (e.exp (t • a)) ω) a)) t := by
  let g := e.exp (t • a)
  let y := T.shift.act g ω
  apply ExpChart.leftVelocity.log (f := fun s : ℝ => T.map ω (e.exp (s • a))) D.smooth
  show HasDerivAt (fun s : ℝ => d.exp.symm ((T.map ω g)⁻¹ * T.map ω (e.exp (s • a)))) (T.jet y a) t
  have eq (s : ℝ) : (T.map ω g)⁻¹ * T.map ω (e.exp (s • a)) = T.map y (e.exp ((s-t) • a)) := by
    have h : e.exp (s • a) = g * e.exp ((s-t) • a) := by
      rw [show g = e.exp (t • a) from rfl,← e.line,add_sub_cancel]
    rw [h,T.cocycle,inv_mul_cancel_left]
  simp only [eq]
  simpa only [Function.comp_def,one_smul] using!
    (T.at_zero y a).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm

variable [FiniteDimensional ℝ L]
include v D in
theorem local_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω a, ‖a‖ ≤ 1 → ‖T.log (e.exp a) ω‖ ≤ C * ‖a‖ := by
  obtain ⟨A,hA,h⟩ := T.log_compact v ((isCompact_closedBall (0:L) 1).image e.exp.continuous)
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (ExpChart.smooth_psi D.smooth).continuous.continuousOn
  obtain ⟨K,hK,k⟩ := T.bounded
  refine ⟨max B 0 * K,by positivity,fun ω a ha => ?_⟩
  let f (t : ℝ) := T.log (e.exp (t • a)) ω
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv f t‖ ≤ max B 0 * K * ‖a‖ := by
    have hm : t • a ∈ closedBall (0:L) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
      simpa only [one_mul] using mul_le_mul ht.2 ha (norm_nonneg _) zero_le_one
    have z := (hB _ (h _ (mem_image_of_mem e.exp hm) ω)).trans (le_max_left B 0)
    rw [show deriv f t = _ from (T.line D a ω t).deriv, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul z
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (k _) (norm_nonneg _))) (norm_nonneg _) (le_max_right _ _))
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun t _ => (T.line D a ω t).differentiableAt) bound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [f,zero_smul,one_smul,e.zero,T.log_zero,sub_zero,norm_one,mul_one] using hh

end RegularHull

end QINilpotent.PaperI.Hull

module

public import QINilpotent.PaperI.ConeEmbedding.Theorem
public import QINilpotent.PaperII.Carnot.Leaf
public import QINilpotent.PaperII.Shared.Iteration
public import QINilpotent.PaperII.Differentiation.Uniqueness

/-! The cost of a single straight lift is controlled by its projected increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} (P : Horizontal e D V)

theorem lift_bound [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ v, dist 1 (P.lift v) ≤ C * ‖v‖ := by
  have hc : Continuous (fun v => dist 1 (P.lift v)) :=
    continuous_const.dist (e.exp.continuous.comp P.incl.continuous_of_finiteDimensional)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hc.continuousOn
  have hpos := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨⟨C,hpos⟩,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,Horizontal.lift,e.zero]
  have hp := norm_pos_iff.mpr hv
  have hr := inv_pos.mpr hp
  have h := hC (‖v‖⁻¹ • v) (by
    simp only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,
      inv_mul_cancel₀ hp.ne',le_refl])
  have hs : dist 1 (P.lift (‖v‖⁻¹ • v)) = ‖v‖⁻¹ * dist 1 (P.lift v) := by
    simpa only [Horizontal.lift,map_one,P.dilate hr] using D.scale hr 1 (e.exp (P.incl v))
  rw [Real.norm_of_nonneg dist_nonneg,hs,inv_mul_le_iff₀ hp,mul_comm] at h
  exact h

end QINilpotent.PaperI.Geometry

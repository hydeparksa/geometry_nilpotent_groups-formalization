module

public import QINilpotent.PaperII.AuditIntro.Parallel
public import QINilpotent.PaperII.AuditExamples.Theorem

/-! Even in the free step-three example the distance between two parallel lines can tend to infinity. Its logarithmic second coordinate grows linearly. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal

noncomputable def along (t : ℝ) : G full := (e full).exp (incl Plane (t • X))
noncomputable def base : G full := (e full).exp (incl Plane Y)

theorem second_coordinate (t : ℝ) :
    ((e full).exp.symm ((along t)⁻¹ * (base * along t))).2.1 = -t := by
  change (mul full (-(incl Plane (t • X))) (mul full (incl Plane Y) (incl Plane (t • X)))).2.1 = _
  simp [mul,incl,X,Y,area]

theorem separate_parallel :
    Tendsto (fun t : ℝ => horizontalDist (e full) (incl Plane) (along t) (base * along t))
      (cocompact ℝ) atTop := by
  let _ := free_layers.metric
  have := free_layers.isometric
  have : LocallyCompactSpace (G full) := (e full).exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C,c,d⟩ := comparison free_layers.stratified
  apply Filter.tendsto_atTop.2
  intro M
  let f (z : G full) := ((e full).exp.symm z).2.1
  have cf : Continuous f := (e full).exp.symm.continuous.snd.fst
  obtain ⟨R,b⟩ := ((compact_ball_one free_layers.dilations (C*M)).image cf).isBounded.subset_closedBall 0
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with t ht
  by_contra! h
  have a : (along t)⁻¹ * (base * along t) ∈ closedBall (1 : G full) (C*M) := by
    rw [mem_closedBall,← dist_mul_left (along t),mul_inv_cancel_left,mul_one,dist_comm]
    exact (d _ _).1.trans (mul_le_mul_of_nonneg_left h.le c.le)
  have z := mem_closedBall.mp (b ⟨_,a,rfl⟩)
  rw [dist_zero_right,show f _ = -t from second_coordinate t,norm_neg] at z
  exact ht.not_ge z

end QINilpotent.PaperII.Audit.Examples

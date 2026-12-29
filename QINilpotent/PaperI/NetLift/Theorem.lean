module

public import QINilpotent.PaperI.NetLift.Compare

/-! Horizontal lifting on polynomially bounded segments preserves the required modulus. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E] {u : Ω → E → ℝ → V}
    (ctrl : Controlled (fun z : Ω × Icc (0:ℝ) 1 => fun x => u z.1 x z.2.val))
    {d : ℕ} (speed : ∀ᶠ R : ℝ in atTop, ∀ ω x, ‖x‖ ≤ R → UnitArc H (R^d) (u ω x))

include H ctrl

theorem controlled_arc (s : SegmentSpeed u) :
    Controlled (fun ω x => e.exp.symm (arc H (u ω x) 1)) := by
  obtain ⟨j,hj⟩ := scaled_arcs H s
  refine ⟨⟨j*c+1+1,by omega,?_⟩,fun k => ?_⟩
  · have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
    obtain ⟨B,hB⟩ := (compact_ball_one D 1).exists_bound_of_continuousOn
      e.exp.symm.continuous.continuousOn
    filter_upwards [hj,expansion_norm H j,eventually_gt_atTop (0:ℝ),eventually_ge_atTop B]
      with R hu hd hR hb ω x hx
    have a := hu ω x hx
    have b := hB _ (mem_closedBall.mpr (curve_unit a.lip a.zero (s := 1) ⟨zero_le_one,le_rfl⟩))
    rw [← restore_log H (by positivity : 0 < R^j),pow_succ R (j*c+1)]
    exact ((D.linear e (R^j)).le_opNorm _).trans (mul_le_mul hd (b.trans hb)
      (norm_nonneg _) (by positivity))
  · obtain ⟨m,hm⟩ := scaled_change H ctrl hj (k+(j*c+1))
    refine ⟨m,?_⟩
    filter_upwards [hm,expansion_norm H j,eventually_gt_atTop (0:ℝ)] with R h hd hR ω x y hx hy he
    have q := h ω x y hx hy he
    have p : 0 < R^j := by positivity
    rw [← restore_log H p (arc H (u ω x) 1),← restore_log H p (arc H (u ω y) 1),
      dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at q
    exact ((D.linear e (R^j)).le_opNorm _).trans ((mul_le_mul hd q (norm_nonneg _)
      (by positivity)).trans_eq (power_cancel hR _ _))

end QINilpotent.PaperI.Geometry

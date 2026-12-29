module

public import QINilpotent.PaperI.ExampleMetric.Length

/-! The ordinary polygon metric has the given topology. The estimate near the origin also shows that this metric separates points. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set Filter Topology
open scoped ContDiff

open Geometry PaperII.Weak Metric
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

variable [FiniteDimensional ℝ L]
    (law : smoothLaw e)

include law

theorem short :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : G, ∀ r : ℝ, Polygon e LinearMap.id x r →
      B*r ≤ 1 → ‖e.exp.symm x‖ ≤ B*r := by
  obtain ⟨K,hK⟩ := (law.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact
      ((isCompact_closedBall (0 : L) 1).prod (isCompact_closedBall (0 : L) 1))
  let B := max 1 (K : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,fun x r w => ?_⟩
  induction w with
  | start => simp [e.exp.symm_apply_eq.mpr e.zero.symm]
  | @step x r w v ih =>
    intro h
    rw [mul_add] at h ⊢
    have hr := w.nonneg
    have hv := norm_nonneg v
    have hb := zero_le_one.trans hB
    have hr' := le_trans (le_add_of_nonneg_right (mul_nonneg hb hv)) h
    have hv' := (le_mul_of_one_le_left hv hB).trans
      ((le_add_of_nonneg_left (mul_nonneg hb hr)).trans h)
    have hx := mem_closedBall_zero_iff.mpr ((ih hr').trans hr')
    have hh := hK.dist_le_mul (e.exp.symm x,v) ⟨hx,mem_closedBall_zero_iff.mpr hv'⟩
      (e.exp.symm x,0) ⟨hx,mem_closedBall_zero_iff.mpr (by simp)⟩
    simp only [ExpChart.product,e.exp.apply_symm_apply,e.zero,mul_one,Prod.dist_eq,
      dist_self,dist_zero_right,max_eq_right hv] at hh
    have d := dist_triangle (e.exp.symm (x * e.exp v)) (e.exp.symm x) 0
    rw [dist_zero_right,dist_zero_right,add_comm] at d
    refine d.trans (add_le_add (ih hr') ?_)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)

theorem log_small (hr : 0 < r) :
    ∃ s > 0, ∀ x : G, length e x < s → ‖e.exp.symm x‖ < r := by
  obtain ⟨B,hB,h⟩ := short e law
  have hp := zero_lt_one.trans_le hB
  refine ⟨min r 1/B,by positivity,fun x hx => ?_⟩
  have hh := (le_length e (x := x)).not.mp (not_le_of_gt hx)
  push Not at hh
  obtain ⟨t,ht,he⟩ := hh
  rw [lt_div_iff₀' hp,lt_min_iff] at he
  exact (h x t ht he.2.le).trans_lt he.1

theorem eq_one (h : length e x = 0) : x = 1 := by
  have he : ‖e.exp.symm x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add ?_) (norm_nonneg _)
    intro r hr
    obtain ⟨s,hs,hh⟩ := log_small e law hr
    simpa using hh x (h.trans_lt hs)
  rw [norm_eq_zero] at he
  exact (e.exp.symm_apply_eq.mp he).trans e.zero

end QINilpotent.PaperI.Examples.Paths

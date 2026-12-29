module

public import QINilpotent.PaperI.HorizontalMetric.Log

/-! The logarithms of polygons of small total length are uniformly small. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)
variable [FiniteDimensional ℝ V]
open Metric

include P

theorem short :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : G, ∀ r : ℝ, Polygon e i x r → B*r ≤ 1 → ‖e.exp.symm x‖ ≤ B*r := by
  obtain ⟨B,hB,hh⟩ := P.single_bound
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
    have he := hh _ ((ih hr').trans hr') v hv'
    rw [ExpChart.product,e.exp.apply_symm_apply] at he
    exact he.trans (add_le_add (ih hr') le_rfl)

theorem log_small (hr : 0 < r) :
    ∃ s > 0, ∀ x : G, P.length x < s → ‖e.exp.symm x‖ < r := by
  obtain ⟨B,hB,h⟩ := P.short
  have hp := zero_lt_one.trans_le hB
  refine ⟨min r 1/B,by positivity,fun x hx => ?_⟩
  have hh := (P.le_length (x := x)).not.mp (not_le_of_gt hx)
  push Not at hh
  obtain ⟨t,ht,he⟩ := hh
  rw [lt_div_iff₀' hp,lt_min_iff] at he
  exact (h x t ht he.2.le).trans_lt he.1

theorem length_eq_zero (h : P.length x = 0) : x = 1 := by
  have he : ‖e.exp.symm x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add ?_) (norm_nonneg _)
    intro r hr
    obtain ⟨s,hs,hh⟩ := P.log_small hr
    simpa using hh x (h.trans_lt hs)
  rw [norm_eq_zero] at he
  exact (e.exp.symm_apply_eq.mp he).trans e.zero

end Presentation

end QINilpotent.PaperI.Geometry

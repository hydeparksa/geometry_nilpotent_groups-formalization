module

public import QINilpotent.PaperI.HorizontalMetric.Log

/-! Path length with the full Lie algebra as velocity space. Uniform bounds for left derivatives imply bounds in this ordinary metric. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set Filter Topology
open scoped ContDiff

open Geometry PaperII.Weak Metric
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

noncomputable def length (x : G) : ℝ :=
  sInf {r | Polygon e LinearMap.id x r}

theorem length_le (h : Polygon e LinearMap.id x r) : length e x ≤ r :=
  csInf_le ⟨0,fun _ hh => Polygon.nonneg hh⟩ h

theorem reach (x : G) : Polygon e LinearMap.id x ‖e.exp.symm x‖ := by
  simpa only [LinearMap.id_apply,e.exp.apply_symm_apply] using
    Polygon.single e LinearMap.id (e.exp.symm x)

theorem le_length : r ≤ length e x ↔ ∀ s, Polygon e LinearMap.id x s → r ≤ s :=
  ⟨fun h _ hs => h.trans (length_le e hs),fun h => le_csInf ⟨_,reach e x⟩ h⟩

theorem nonneg (x : G) : 0 ≤ length e x := (le_length e).mpr fun _ w => w.nonneg

@[simp] theorem length_one : length e 1 = 0 := le_antisymm (length_le e .start) (nonneg e _)

theorem length_log (x : G) : length e x ≤ ‖e.exp.symm x‖ := length_le e (reach e x)

theorem length_inv (x : G) : length e x⁻¹ = length e x := by
  refine le_antisymm ((le_length e).mpr fun _ w => length_le e w.reverse) ?_
  refine (le_length e).mpr fun _ w => length_le e ?_
  simpa using w.reverse

theorem length_mul (x y : G) : length e (x*y) ≤ length e x + length e y := by
  rw [← sub_le_iff_le_add,le_length]
  intro s h
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_length]
  intro t k
  exact sub_le_iff_le_add'.mpr (length_le e (h.join k))

theorem length_sub (x y : G) : length e y - length e x ≤ ‖e.exp.symm (x⁻¹*y)‖ := by
  rw [sub_le_iff_le_add']
  have h := length_mul e x (x⁻¹*y)
  rw [mul_inv_cancel_left] at h
  exact h.trans (add_le_add le_rfl (length_log e _))

end QINilpotent.PaperI.Examples.Paths

module

public import QINilpotent.PaperI.PowerPhysical.Theorem

/-! The exact two-thirds estimate for every scalar reading modulo the common kernel, on the subgroup over the first kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe v
variable {G L U Z : Type*} {κ : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {N : Submodule ℝ L}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {P : L →ₗ[ℝ] U} {f : Flag.Frame t κ}
    {d : Dual ℝ U → G → ℝ≥0∞ → ℝ}
variable {D J : Subgroup G} [Fintype κ] (h : GroupPowers e N P f d D J)

include h
theorem GroupPowers.mod_restricted (rows : RowSize J d) : ModPower J d t.common (2/3) := by
  intro l hl
  refine rows.span (s := range (reading f)) (by norm_num : (0:ℝ) ≤ 2/3) ?_ ?_
  · rintro _ ⟨k,rfl⟩
    have hu : (f.w k:ℝ) ≤ 1 := by exact_mod_cast (f.bounds k).2
    exact (h.restricted k).raise (by linarith)
  have he : l.comp (kept f) = l := by
    apply LinearMap.ext
    intro x
    change l (x - dismissed f x) = _
    rw [map_sub,(Submodule.mem_dualAnnihilator _).mp hl _ (dismissed_mem f x),sub_zero]
  rw [← he,← read_dual]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self k))

end QINilpotent.PaperI.Powers

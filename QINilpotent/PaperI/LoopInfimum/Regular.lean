module

public import QINilpotent.PaperI.LoopInfimum.Powers
public import QINilpotent.PaperI.PowerPhysical.Restricted

/-! Regular rows only see the half-weight coordinates. Both initial group bounds follow from this. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    (f : Flag.Frame T ι) {x y : U} {l : Dual ℝ U}
variable {G : Type*} [Group G] [TopologicalSpace G] {D J : Subgroup G}
    {w : Dual ℝ U → G → ℝ≥0∞ → ℝ} {a : ℝ}

theorem above_half (i : ι) (hi : 1/2 < f.w i) : f.e i ∈ Traces.radical T := by
  intro x y hy
  have he : (T.T (f.e i)).flip y = 0 := by
    refine f.e.ext fun j => ?_
    exact f.above_two (f.in_layer rfl) (f.in_layer rfl) (f.first_le hy)
      (by linarith [(f.bounds j).1])
  exact DFunLike.congr_fun he x

theorem regular_half (hl : l ∈ (Traces.radical T).dualAnnihilator)
    (i : ι) (hi : l (f.e i) ≠ 0) : f.w i = 1/2 := by
  refine le_antisymm ?_ (f.bounds i).1
  by_contra! h
  exact hi ((Submodule.mem_dualAnnihilator _).mp hl _ (above_half f i h))

theorem regular_common (hl : l ∈ (Traces.radical T).dualAnnihilator) :
    l ∈ T.common.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ hx =>
    (Submodule.mem_dualAnnihilator _).mp hl _ (Traces.first_le_radical T (T.common_le_first hx))

variable [Fintype ι]

theorem power_readings (rows : RowSize D w) (ha : 0 ≤ a)
    (hl : l ∈ T.common.dualAnnihilator)
    (h : ∀ i, l (f.e i) ≠ 0 → PowerOn D (w (reading f i)) a) :
    PowerOn D (w l) a := by
  refine rows.span (s := reading f '' {i | l (f.e i) ≠ 0}) ha ?_ ?_
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  have he : l.comp (kept f) = l := by
    apply LinearMap.ext
    intro x
    change l (x - dismissed f x) = _
    rw [map_sub,(Submodule.mem_dualAnnihilator _).mp hl _ (dismissed_mem f x),sub_zero]
  have hsum := (read_dual f l).trans he
  suffices hh : (∑ i, l (f.e i) • reading f i) ∈
      Submodule.span ℝ (reading f '' {i | l (f.e i) ≠ 0}) from by rwa [hsum] at hh
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : l (f.e i) = 0
  · rw [hi,zero_smul]; exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {N : Submodule ℝ L} {P : L →ₗ[ℝ] U} {f}
    (p : GroupPowers e N P f w D J)
include p

theorem initial_whole (rows : RowSize D w) : prices T D w (1/2) := by
  intro l hl
  refine power_readings f rows (by norm_num) (regular_common hl) fun i hi => ?_
  exact (p.ordinary i).raise (by rw [regular_half f hl i hi]; norm_num)

theorem initial_passive (rows : RowSize J w) : prices T J w (1/3) := by
  intro l hl
  refine power_readings f rows (by norm_num) (regular_common hl) fun i hi => ?_
  exact (p.restricted i).raise (by rw [regular_half f hl i hi]; norm_num)

end QINilpotent.PaperI.Loops

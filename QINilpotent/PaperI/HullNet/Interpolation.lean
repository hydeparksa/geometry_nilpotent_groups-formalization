module

public import QINilpotent.PaperI.HullNet.Charts

/-! Process the sites in a fixed order. A zero cut-off has no effect, a unit cut-off makes the previous value irrelevant. Hence one list and any initial value give the interpolant throughout each small chart. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

noncomputable def blend (d : ExpChart H M) (z : H) (t : ℝ) (w : H) : H :=
  z * d.exp (t • d.exp.symm (z⁻¹*w))

theorem blend_zero (d : ExpChart H M) (z w : H) : blend d z 0 w = z := by
  rw [blend,zero_smul,d.zero,mul_one]

theorem blend_one (d : ExpChart H M) (z w : H) : blend d z 1 w = w := by
  rw [blend,one_smul,d.exp.apply_symm_apply,mul_inv_cancel_left]

noncomputable def step (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x : G) (z : H)
    (y : G) : H := blend d z (weight e x y) (f y)

theorem restart (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x : G)
    {a : List G} {y : G} (hy : y ∈ a) (one : weight e x y = 1) (u v : H) :
    a.foldl (step e d f x) u = a.foldl (step e d f x) v := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hy
  simp only [List.foldl_append,List.foldl_cons,step,one,blend_one]

namespace Grid
variable (N : Grid e) [LinearOrder G]

noncomputable def order (x : G) : List G := (N.near x).sort

noncomputable def interpolate (d : ExpChart H M) (f : G → H) (x : G) : H :=
  (N.order x).foldl (step e d f x) 1

omit [LinearOrder G] in
open scoped Classical in
theorem inactive (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x : G)
    (a : List G) (u : H) :
    (a.filter fun y => decide (weight e x y ≠ 0)).foldl (step e d f x) u =
      a.foldl (step e d f x) u := by
  rw [List.foldl_filter]
  congr 1
  funext z y
  by_cases he : weight e x y = 0
  · simp [he,step,blend_zero]
  simp [he]

open scoped Classical in
theorem same_order (x : G) {t : L} (ht : ‖t‖ ≤ N.radius) :
    let a := fun y => decide (weight e (x * e.exp t) y ≠ 0)
    (N.order (x * e.exp t)).filter a = (N.order x).filter a := by
  intro a
  have sort (z : G) : ((N.order z).filter a).SortedLT :=
    ((N.near z).sortedLT_sort.pairwise.filter _).sortedLT
  apply (sort _).eq_of_mem_iff (sort _)
  intro y
  have eq (z : G) (s : L) (hs : ‖s‖ ≤ N.radius) :
      y ∈ (N.order z).filter (fun w => decide (weight e (z * e.exp s) w ≠ 0)) ↔
      y ∈ N.sites ∧ weight e (z * e.exp s) y ≠ 0 := by
    simp only [order,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨fun h => ⟨((N.located z y).mp h.1).1,h.2⟩,
      fun h => ⟨N.covers z y h.1 s hs h.2,h.2⟩⟩
  have hy := eq (x * e.exp t) 0 (by rw [norm_zero]; exact N.pos.le)
  rw [e.zero,mul_one] at hy
  exact hy.trans (eq x t ht).symm

theorem on_chart (d : ExpChart H M) (f : G → H) (x : G) {t : L} (ht : ‖t‖ ≤ N.radius)
    (z : H) :
    N.interpolate d f (x * e.exp t) = (N.order x).foldl (step e d f (x * e.exp t)) z := by
  obtain ⟨y,hy,one⟩ := N.anchor x
  have mem : y ∈ N.order x :=
    (Finset.mem_sort _).mpr (N.covers x y hy t ht (by rw [one t ht]; exact one_ne_zero))
  rw [interpolate,← inactive, N.same_order x ht,inactive]
  exact restart e d f _ mem (one t ht) _ _

end Grid

end QINilpotent.PaperI.Hull

module

public import QINilpotent.PaperII.Euler.Metric

/-! Restriction of a graded action to the first stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {n j : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C] {A : LinearAction C L}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem layer_of_weight (H : Stratified e D i c) {x : L} (h : D.linear e 2 x = (2:ℝ) • x) :
    i (H.first x) = x := by
  rw [H.incl_first]
  calc
    _ = ∑ j ∈ Finset.range (c+1), H.layer j x := by
      symm
      refine Finset.sum_eq_single_of_mem 0 (by simp) fun j _ hj => ?_
      have q := H.layer_scale j (by norm_num : (0:ℝ) < 2) x
      rw [h,map_smul] at q
      have ne : (2:ℝ) ≠ 2^(j+1) := by
        simpa using (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne
          (by omega : 1 ≠ j+1)
      exact (smul_eq_zero.mp (show ((2:ℝ)-2^(j+1)) • H.layer j x = 0 by
        rw [sub_smul,q,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    _ = _ := layer_sum H x

namespace Graded

variable (h : Graded e D A) (H : Stratified e D i c)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
include h in
theorem preserves (k : C) (x : V) :
    i (H.first (A.act k (i x))) = A.act k (i x) := by
  have two : (0:ℝ) < 2 := by norm_num
  apply layer_of_weight H
  rw [h.scale k two,H.linear_first two,map_smul]

noncomputable def horizontal : LinearAction C V where
  act := {
    toFun k := H.first.toContinuousLinearMap.comp ((A.act k).comp i.toContinuousLinearMap)
    map_one' := by
      rw [map_one]
      exact ContinuousLinearMap.ext H.first_incl
    map_mul' k l := by
      rw [map_mul]
      apply ContinuousLinearMap.ext
      intro x
      change H.first (A.act k (A.act l (i x))) =
        H.first (A.act k (i (H.first (A.act l (i x)))))
      rw [h.preserves H] }
  cont := continuous_const.clm_comp (A.cont.clm_comp continuous_const)

theorem horizontal_apply (k : C) (x : V) :
    i ((h.horizontal H).act k x) = A.act k (i x) := h.preserves H k x

end Graded

end QINilpotent.PaperII.Euler

module

public import QINilpotent.PaperI.FibreDegree.Weights

/-! On relations each output coordinate depends only on the matching homogeneous component. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → N} (hf : LipschitzWith K F)
    (one : F 1 = 1) (left : ∀ a, π a = 1 → ∀ x, F (a*x) = F a * F x)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]

include H T h hf one left

theorem matched_layer (k : ℕ) {x : G} (hx : π x = 1) :
    T.layer k (d.exp.symm (F x)) =
      T.layer k (d.exp.symm (F (e.exp (H.layer k (e.exp.symm x))))) := by
  obtain ⟨y,rfl⟩ := e.exp.surjective x
  obtain ⟨A,hA⟩ := linear_fibre H h hf one left
  rw [hA y hx,e.exp.symm_apply_apply,hA _ (ker_layer H T h hx k)]
  calc
    _ = T.layer k (A (∑ j ∈ Finset.range c, H.layer j y)) := by rw [sum_layers]
    _ = _ := by
      rw [map_sum,map_sum,Finset.sum_eq_single k]
      · intro j _ hj
        exact off_degree H T h hf one hA hj (H.layer_mem _ _) (ker_layer H T h hx j)
      · intro hk
        have hm := H.layer_mem k y
        rw [H.higher_zero (le_of_not_gt (mt Finset.mem_range.mpr hk)),Submodule.mem_bot] at hm
        rw [hm,map_zero,map_zero]

theorem cubic_vanish [FiniteDimensional ℝ V]
    (cubic : ∀ y ∈ stratum e i 2, π (e.exp y) = 1 → T.truncation.z (F (e.exp y)) = 0)
    {x : G} (hx : π x = 1) : T.truncation.z (F x) = 0 := by
  have hh : π (e.exp (e.exp.symm x)) = 1 := by rw [e.exp.apply_symm_apply,hx]
  exact (matched_layer H T h hf one left 2 hx).trans
    (cubic _ (H.layer_mem _ _) (ker_layer H T h hh 2))

end QINilpotent.PaperI.Geometry

module

public import QINilpotent.PaperI.ThresholdFlag.Basic

/-! Projection onto a finite orthogonal sum of invariant subspaces. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {ι : Type*} [Fintype ι]

noncomputable def total (M : ι → Space S) : Space S where
  W := {
    carrier := {x : E | ∑ i, (M i).P x = x}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by
      change ∑ i, (M i).P (x + y) = x + y
      simp only [map_add,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
    smul_mem' := fun r x hx => by
      change ∑ i, (M i).P (r • x) = r • x
      simp only [map_smul,← Finset.smul_sum]
      exact congrArg (r • ·) hx }
  closed := isClosed_eq (continuous_finsetSum _ fun i _ => (M i).P.continuous) continuous_id
  stable := by
    intro g x hx
    change ∑ i, (M i).P (S.T g x) = S.T g x
    simp only [Space.comm,← _root_.map_sum]
    exact congrArg (S.T g) hx

omit [TopologicalSpace G] in
theorem total_proj (M : ι → Space S) (orth : ∀ i j, i ≠ j → (M i).W ≤ (M j).Wᗮ)
    (x : E) : (total M).P x = ∑ i, (M i).P x := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change ∑ j, (M j).P (∑ i, (M i).P x) = ∑ i, (M i).P x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_sum,Finset.sum_eq_single j,(M j).eq ((M j).mem _)]
    · exact fun i _ ne => (M j).kill (orth i j ne ((M i).mem x))
    simp
  intro w hw
  change ∑ i, (M i).P w = w at hw
  rw [inner_sub_left,sum_inner]
  simp_rw [Space.symm,← inner_sum,hw,sub_self]

end Threshold

end QINilpotent.PaperI

module

public import QINilpotent.PaperI.WordLift.Arc
public import QINilpotent.PaperI.NetCover.Theorem

/-! The horizontal coordinate and the square of the Carnot distance control small logarithms. -/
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

include H

theorem quadratic_log :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, dist g 1 ≤ 1 →
      ‖e.exp.symm g‖ ≤ B * (‖H.horizontal.p g‖ + dist g 1 ^ 2) := by
  have local_bound (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ g : G, dist g 1 ≤ 1 →
      ‖H.layer j (e.exp.symm g)‖ ≤ B * (‖H.horizontal.p g‖ + dist g 1 ^ 2) := by
    cases j with
    | zero =>
      let A := i.toContinuousLinearMap
      refine ⟨‖A‖,norm_nonneg _,fun g _ => ?_⟩
      rw [← H.incl_first]
      exact (A.le_opNorm (H.horizontal.p g)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _))
    | succ k =>
      obtain ⟨B,hB⟩ := layer_bound H (k+1)
      refine ⟨B,B.coe_nonneg,fun g hg => (hB g).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one dist_nonneg hg ?_).trans (le_add_of_nonneg_left
          (norm_nonneg _))) B.coe_nonneg)⟩
      omega
  choose B hB b using local_bound
  refine ⟨∑ j ∈ Finset.range c, B j,Finset.sum_nonneg fun j _ => hB j,fun g hg => ?_⟩
  conv => lhs; rw [← H.sum_layers (e.exp.symm g)]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => b j g hg)

end QINilpotent.PaperI.Geometry

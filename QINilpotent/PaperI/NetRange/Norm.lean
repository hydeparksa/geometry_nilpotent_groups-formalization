module

public import QINilpotent.PaperI.NetRange.Stretch

/-! The diagonal maps have a common bound after division by the largest possible side length. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} [Fintype ι] [FiniteDimensional ℝ V]

theorem stretch_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r t : ℝ, 0 ≤ r → 1 ≤ t → ∀ v : V,
      ‖stretch f r t v‖ ≤ C * (r * t ^ (1 / 2 : ℝ)) * ‖v‖ := by
  let c := fun j => ‖(f.e.coord j).toContinuousLinearMap‖ * ‖f.e j‖
  refine ⟨∑ j, c j,Finset.sum_nonneg (fun _ _ => by dsimp [c]; positivity),fun r t hr ht v => ?_⟩
  have hp := zero_le_one.trans ht
  have he : ∑ j, f.e.coord j v • f.e j = v := f.e.sum_repr v
  conv => lhs; rw [← he,map_sum]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,stretch_basis,norm_smul,norm_smul]
  refine (mul_le_mul ((f.e.coord j).toContinuousLinearMap.le_opNorm v)
    (mul_le_mul_of_nonneg_right (side_le f hr ht j) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq ?_
  dsimp only [c]
  ring

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem map_cost (A : V →ₗ[ℝ] V) {C : ℝ} (h : ∀ v, ‖A v‖ ≤ C * ‖v‖) (w : List V) :
    wordCost (w.map A) ≤ C * wordCost w := by
  induction w with
  | nil => simp [wordCost]
  | cons v w ih =>
    rw [List.map_cons,wordCost,wordCost,mul_add]
    exact add_le_add ih (h v)

end QINilpotent.PaperI.Geometry

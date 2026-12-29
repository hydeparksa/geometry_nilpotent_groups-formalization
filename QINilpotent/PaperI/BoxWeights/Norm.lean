module

public import QINilpotent.PaperI.BoxWeights.Columns

/-! The interpolation operator has a fixed bound on the columns, independent of the side lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι] [FiniteDimensional ℝ V]

theorem interpolate_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ι → V) (b : ℝ), 0 ≤ b → (∀ j, ‖v j‖ ≤ b) →
      ∀ x, ‖interpolate f v x‖ ≤ C * b * ‖x‖ := by
  let c j := ‖(f.e.coord j).toContinuousLinearMap‖ * ‖(piece f (f.w j)).toContinuousLinearMap‖
  refine ⟨∑ j, c j,Finset.sum_nonneg fun _ _ => by dsimp [c]; positivity,?_⟩
  intro v b hb h x
  have he : ∑ j, f.e.coord j x • f.e j = x := f.e.sum_repr x
  conv => lhs; rw [← he,map_sum]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,interpolate_eval,norm_smul]
  have h₁ := (f.e.coord j).toContinuousLinearMap.le_opNorm x
  have h₂ := ((piece f (f.w j)).toContinuousLinearMap.le_opNorm (v j)).trans
    (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [c]
  ring

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem interpolate_sub (v : ι → V) {A : V →ₗ[ℝ] V} (ha : IsBlock f A) :
    interpolate f (fun j => v j - A (f.e j)) = interpolate f v - A := by
  refine f.e.ext fun j => ?_
  rw [LinearMap.sub_apply,interpolate_eval,interpolate_eval,map_sub,piece_self f (ha _ _ (f.in_layer rfl))]

end QINilpotent.PaperI.Geometry

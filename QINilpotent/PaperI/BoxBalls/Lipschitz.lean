module

public import QINilpotent.PaperI.BoxDiagonal.Theorem

/-! The coarse product of the two scale parameters suffices for the images of ordinary balls. -/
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
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {H} (U : Substitution H) [IsIsometricSMul G G] [Fintype ι]

theorem boxAction_lipschitz :
    ∃ B : ℝ, 0 < B ∧ ∀ {r t : ℝ}, 0 < r → 1 ≤ t → ∀ x y,
      dist (boxAction f U r t x) (boxAction f U r t y) ≤ B * (r*t) * dist x y := by
  obtain ⟨K,hK,hs⟩ := stretch_norm f
  obtain ⟨C,hC,hu⟩ := U.uniform
  refine ⟨C * (K+1) + 1,by positivity,?_⟩
  intro r t hr ht x y
  have ht' := zero_lt_one.trans_le ht
  have up : t ^ (1 / 2 : ℝ) ≤ t :=
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq
      (Real.rpow_one t)
  have gen (v : V) : ‖stretch f r t v‖ ≤ (K+1) * (r*t) * ‖v‖ :=
    (hs _ _ hr.le ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (lt_add_one _).le (mul_le_mul_of_nonneg_left up hr.le)
        (by positivity) (by positivity)) (norm_nonneg _))
  refine (hu _ _ (by positivity) gen x y).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lt_add_one _).le
    (by positivity)) dist_nonneg

end QINilpotent.PaperI.Geometry

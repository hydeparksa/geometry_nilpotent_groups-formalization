module

public import QINilpotent.PaperI.NetCurve.Insert

/-! Compare right quotients of two left increments. Their first layer sees only the two projection errors. -/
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
    [IsIsometricSMul G G]

omit [IsTopologicalGroup G] in
theorem right_size (x y : G) : dist (x*y⁻¹) 1 ≤ dist x 1 + dist y 1 := by
  refine (dist_triangle _ x _).trans ?_
  have he : dist (x*y⁻¹) x = dist y 1 := by
    rw [show dist (x*y⁻¹) x = dist y⁻¹ 1 from by simpa using dist_mul_left x y⁻¹ 1,
      ← dist_mul_left y,mul_inv_cancel,mul_one,dist_comm]
  rw [he,add_comm]

omit [IsTopologicalGroup G] in
theorem increment_size (x y : G) : dist (x⁻¹*y) 1 = dist x y := by
  rw [← dist_mul_left x,mul_inv_cancel_left,mul_one,dist_comm]

include H in
omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem increment_projection (x y u v : G) :
    ‖H.horizontal.p ((x⁻¹*y)*(u⁻¹*v)⁻¹)‖ ≤
      dist (H.horizontal.p x) (H.horizontal.p u) + dist (H.horizontal.p y) (H.horizontal.p v) := by
  rw [dist_eq_norm,dist_eq_norm]
  have e : H.horizontal.p ((x⁻¹*y)*(u⁻¹*v)⁻¹) =
      -(H.horizontal.p x - H.horizontal.p u) + (H.horizontal.p y - H.horizontal.p v) := by
    simp only [H.horizontal.add,H.horizontal.inv]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (by rw [norm_neg])

end QINilpotent.PaperI.Geometry

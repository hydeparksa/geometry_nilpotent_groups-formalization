module

public import QINilpotent.PaperI.BoxBalls.Approximation

/-! Two points on a dilation orbit eliminate the unknown linear map, without comparing consecutive approximants. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {u : G → V} {x y : G} {r b E : ℝ}

theorem radial_comparison {A : V →ₗ[ℝ] V} {E' : ℝ}
    (hb : 0 < b) (h : ‖u (x*y) - u x - A (P.p y)‖ ≤ E)
    (h' : ‖u (x * D.δ b⁻¹ y) - u x - A (P.p (D.δ b⁻¹ y))‖ ≤ E') :
    ‖u (x*y) - u x‖ ≤ b * ‖u (x * D.δ b⁻¹ y) - u x‖ + (E + b*E') := by
  rw [P.scale (inv_pos.mpr hb),map_smul] at h'
  have eq := norm_sub_le (u (x*y) - u x - A (P.p y))
    (b • (u (x * D.δ b⁻¹ y) - u x - b⁻¹ • A (P.p y)))
  rw [norm_smul,Real.norm_of_nonneg hb.le,smul_sub,smul_inv_smul₀ hb.ne',sub_sub_sub_cancel_right] at eq
  have t := norm_le_norm_add_norm_sub (b • (u (x * D.δ b⁻¹ y) - u x)) (u (x*y) - u x)
  rw [norm_smul,Real.norm_of_nonneg hb.le,norm_sub_rev (b • (u (x * D.δ b⁻¹ y) - u x)) (u (x*y) - u x)] at t
  exact t.trans (add_le_add le_rfl (eq.trans (add_le_add h (mul_le_mul_of_nonneg_left h' hb.le))))

theorem BallFit.compare (a : BallFit P u x r E) (hb : 0 < b) (hy : dist 1 y ≤ r)
    (hy' : dist 1 y ≤ b*r) :
    ‖u (x*y) - u x‖ ≤ b * ‖u (x * D.δ b⁻¹ y) - u x‖ + (1+b)*E := by
  obtain ⟨A,hA⟩ := a
  have w := D.scale (inv_pos.mpr hb) 1 y
  rw [map_one] at w
  rw [add_mul,one_mul]
  exact radial_comparison hb (hA hy) (hA (w.le.trans ((inv_mul_le_iff₀ hb).mpr hy')))

end QINilpotent.PaperI.Geometry

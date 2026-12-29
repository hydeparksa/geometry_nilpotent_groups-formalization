module

public import QINilpotent.PaperI.VariationProjection.Limit

/-! The effect of a common left translation on differences of the two higher coordinates with fixed first projection. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {R : Triple V Z} (T : Truncation P R)

theorem left_second {a x y : G} (h : P.p x = P.p y) (ε : ℝ) (v : V) :
    ε⁻¹ • (T.w (a*x) v - T.w (a*y) v) = second T ε x v - second T ε y v := by
  simp only [second,mul_w,h,add_apply,smul_apply,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,smul_sub]

theorem left_third {a x y : G} (h : P.p x = P.p y) (ε : ℝ) :
    ε⁻¹ • (T.z (a*x) - T.z (a*y)) = third T ε x - third T ε y +
      (1/2:ℝ) • (second T ε x (P.p a) - second T ε y (P.p a)) := by
  simp only [second,third,mul_z,h,smul_apply]
  module

end QINilpotent.PaperI.Geometry.Variation

module

public import QINilpotent.PaperI.VariationLaw.Product

/-! A horizontal conjugation acts on the first three logarithmic coordinates by the exponential of minus the adjoint. -/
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

def transport (P : Horizontal e D V) (v : V) (x : G) : G := (P.lift v)⁻¹ * x * P.lift v

omit [FiniteDimensional ℝ V] in
theorem transport_p (P : Horizontal e D V) (v : V) (x : G) :
    P.p (transport P v x) = P.p x := by
  rw [transport,P.add,P.add,P.inv]
  abel

omit [FiniteDimensional ℝ V] in
theorem transport_eq (P : Horizontal e D V) (v : V) (x : G) :
    P.lift v * transport P v x = x * P.lift v := by
  rw [transport,← mul_assoc,mul_inv_cancel_left]

theorem transport_w (v : V) (x : G) :
    T.w (transport P v x) = T.w x - cross R v (P.p x) := by
  have g := congrArg T.w (transport_eq P v x)
  rw [mul_w,mul_w,transport_p,lift_w,zero_add,add_zero,
    show P.p (P.lift v) = v from P.proj v,alternating R (P.p x) v] at g
  rw [eq_sub_of_add_eq g]
  module

theorem transport_z (v : V) (x : G) :
    T.z (transport P v x) = T.z x - T.w x v + (1/2:ℝ) • cross R v (P.p x) v := by
  have g := congrArg T.z (transport_eq P v x)
  rw [mul_z,mul_z,transport_p,lift_z,zero_add,add_zero,transport_w,lift_w,
    show P.p (P.lift v) = v from P.proj v,alternating R (P.p x) v,
    neg_apply,sub_apply,
    zero_apply,← map_neg,neg_sub] at g
  have e := add_right_cancel g
  rw [eq_sub_of_add_eq e]
  module

end QINilpotent.PaperI.Geometry.Variation

module

public import QINilpotent.PaperI.BoxPolynomial.Theorem

/-! The second and third coordinate identities for a product and the values on a horizontal one-parameter subgroup. -/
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

theorem mul_w (x y : G) :
    T.w (x*y) = T.w x + T.w y + (1/2:ℝ) • cross R (P.p x) (P.p y) :=
  congrArg (fun c : Coords V Z => c.2.1) (T.product x y)

theorem mul_z (x y : G) :
    T.z (x*y) = T.z x + T.z y + (1/2:ℝ) • (T.w y (P.p x) - T.w x (P.p y)) +
      (1/12:ℝ) • cross R (P.p x) (P.p y) (P.p x - P.p y) :=
  congrArg (fun c : Coords V Z => c.2.2) (T.product x y)

theorem lift_w (a : V) : T.w (P.lift a) = 0 :=
  congrArg (fun c : Coords V Z => c.2.1) (T.law.axis a)

theorem lift_z (a : V) : T.z (P.lift a) = 0 :=
  congrArg (fun c : Coords V Z => c.2.2) (T.law.axis a)

theorem unit_w : T.w 1 = 0 := congrArg (fun c : Coords V Z => c.2.1) T.law.unit

theorem unit_z : T.z 1 = 0 := congrArg (fun c : Coords V Z => c.2.2) T.law.unit

theorem alternating (R : Triple V Z) (a b : V) : cross R a b = -cross R b a :=
  ContinuousLinearMap.ext fun v => R.skew v a b

end QINilpotent.PaperI.Geometry.Variation

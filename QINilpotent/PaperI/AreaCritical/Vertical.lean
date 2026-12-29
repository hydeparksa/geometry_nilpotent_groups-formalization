module

public import QINilpotent.PaperI.AreaCritical.Cost
public import QINilpotent.PaperI.AreaCommute.Split

/-! A field on the commuting pair and its restriction to the horizontal axis. The square estimate concerns the vertical increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}


variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} {S₀ : Action G (Hilbert μ)}
    {x₀ y y₀ : Hilbert μ} {g f₀ g₀ : G → Hilbert μ}

structure Vertical (e : ExpChart G L) (ν : Measure G) (σ : DyadicLaw G)
    (S S₀ : Action G (Hilbert μ)) (Y Z : L) (s : ℝ)
    (f f₀ : G → Hilbert μ) (x y : Hilbert μ) : Prop where
  full : ∀ n, Regular (sample σ f n)
  axis : ∀ n, Regular (sample σ f₀ n)
  origin : f 1 = f₀ 1
  horizontal : Velocity e S Y f x
  vertical : Velocity e S Z f y
  restricted : Velocity e S₀ Y f₀ x
  fixed : ∀ g (t : ℝ), f₀ (g * e.exp (t • Z)) = f₀ g
  stationary : ∀ g (t : ℝ), S₀.T (g * e.exp (t • Z)) x = S₀.T g x
  commute : ∀ n, Crosses e Y Z (sample σ f n)
  moments : PolyMoments μ x
  other : PolyMoments μ y
  cost : BoxCost s (sample σ (f - f₀))
  square : SquareBoxes ν (normalised σ s (f - f₀))

variable (k : Vertical e ν σ S S₀ Y Z s f f₀ x y)
    (j : Vertical e ν σ S S₀ Y Z s g g₀ x₀ y₀)
    (I : Letter e σ S Y a) (I₀ : Letter e σ S₀ Y a) (J : Letter e σ S Z (2*s))

namespace Vertical
include k

omit [BorelSpace G] in
theorem delta : Velocity e S Z (f - f₀) y := by
  intro u
  simp only [Pi.sub_apply,k.fixed]
  exact (k.vertical u).sub_const _

omit [BorelSpace G] in
theorem regular [IsProbabilityMeasure μ] (n : ℕ) :
    Regular (sample σ (f - f₀) n) :=
  (k.full n).sub (k.axis n)

omit [BorelSpace G] in
theorem normal [IsProbabilityMeasure μ] (n : ℕ) :
    Regular (normalised σ s (f - f₀) n) :=
  (k.regular n).smul (continuous_const (y := ((2^n:ℝ)^s)⁻¹))

omit [BorelSpace G] in
theorem fresh [IsProbabilityMeasure μ] (hs : 0 < s) : J.flow.Fresh (1/2) y :=
  J.fresh_vertical hs k.other.all (sub_eq_zero.mpr k.origin) k.delta k.cost

include J in
omit [BorelSpace G] in
theorem axis_zero (n : ℕ) : DAlong e Z (sample σ f₀ n) (fun _ => 0) := by
  intro u
  simp only [sample,map_mul,J.dilation,k.fixed]
  exact hasDerivAt_const _ _

include J in
omit [BorelSpace G] in
theorem velocity_zero (n : ℕ) :
    DAlong e Z (fun u => (2^n:ℝ)^a • shifted σ S₀ x n u) (fun _ => 0) := by
  intro u
  simp only [shifted,map_mul (σ.act _),J.dilation,k.stationary]
  exact hasDerivAt_const _ _

end Vertical

end QINilpotent.PaperI.Areas

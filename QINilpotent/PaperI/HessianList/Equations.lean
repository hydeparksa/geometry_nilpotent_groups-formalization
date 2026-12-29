module

public import QINilpotent.PaperI.HessianList.Potential

/-! Physical derivatives are taken before applying any dilation. The last derivative in the error term will be weak. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    {N : Submodule ℝ M} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X : L}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
variable {R : Potential S T} {A : Coefficients Ω U}

structure Equations (R : Potential S T) (e : ExpChart G L) (X : L)
    (A : Coefficients Ω U) : Prop where
  velocity : ∀ l : Dual ℝ U, PolyMoments μ (fun ω => l (A.v ω))
  fixed : PolyMoments μ A.c
  linear : ∀ i, PolyMoments μ (fun ω => A.l ω i)
  lower : ∀ i, PolyMoments μ (A.lower i)
  error : Varies μ (R.error A)
  interior : ∀ i, Varies μ (R.interior A i)
  df : ∀ (l : Dual ℝ U) (g : G),
    Rate μ (fun t ω => l (R.f (g * e.exp (t • X)) ω))
      (fun ω => l (R.f g ω)) (fun ω => l (A.v (R.P.shift g ω)))
  dk : ∀ i g, Rate μ (fun t => R.k i (g * e.exp (t • X))) (R.k i g) (R.kVelocity A i g)
  dM : ∀ g, Rate μ (fun t => R.M (g * e.exp (t • X))) (R.M g)
    (fun ω => R.main A.i g ω + R.error A g ω)
  ordered : ∀ i g, Rate μ (fun t => R.main i (g * e.exp (t • X))) (R.main i g)
    (R.interior A i g)

theorem Potential.main_varies [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (R : Potential S T) (i : U) : Varies μ (R.main i) :=
  (R.second i).neg.add ((R.first.triple R.first (.fixed i) T).div 2)

end QINilpotent.PaperI.Powers

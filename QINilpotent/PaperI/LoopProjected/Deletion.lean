module

public import QINilpotent.PaperI.LoopProjected.Spatial

/-! The time derivative of the subtraction vanishes precisely, without any loss of height. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    {σ : DyadicLaw G} {b : ℝ} (law : smoothLaw e)
    (J : Letter e σ S (w false) b)

include J in
theorem deleted (R : Potential S T) (u : ℝ) :
    Estimates.D law (w false) (observe ν σ e u (π.project R).third) = 0 := by
  have zero := Varies.fixed (μ := μ) (G := G) (0:ℝ)
  have he (g : G) : zero.field g = 0 := Lp.ext ((zero.ae g).trans (Lp.coeFn_zero _ _ _).symm)
  rw [observe_derivative ν σ law J (π.project R).third zero]
  · funext n
    apply LinearMap.ext
    intro φ
    simp [observe_apply,he]
  intro g
  simp only [Projection.project,Function.comp_apply,map_mul,π.time,mul_one]
  exact Rate.fixed (R.third.all _)

end QINilpotent.PaperI.Loops

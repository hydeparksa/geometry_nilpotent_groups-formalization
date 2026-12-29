module

public import QINilpotent.PaperI.HessianUnit.Derivative

/-! Paper I §9, eq:hessian. The order of differentiation and both length exponents are explicit. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (σ : DyadicLaw G) {a b d : ℝ}
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
    (law : smoothLaw e) (I : Letter e σ S X a) (J : Letter e σ S Y b)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (hI : Equations R e X A) (hJ : Equations R e Y B)

include I hI

theorem first_observation (r : ℝ) :
    Estimates.D law X (observe ν σ e r R.third) =
      observe ν σ e (r-a) (R.main_varies A.i) + observe ν σ e (r-a) hI.error := by
  rw [observe_derivative ν σ law I R.third ((R.main_varies A.i).add hI.error) hI.dM]
  exact observe_add ν σ e _ _ _ _ fun _ => ae_eq_refl _

include J hJ in
theorem hessian (r : ℝ) :
    Estimates.D law Y (Estimates.D law X (observe ν σ e r R.third)) =
      observe ν σ e (r-a-b) (hJ.interior A.i) +
        Estimates.D law Y (observe ν σ e (r-a) hI.error) := by
  rw [first_observation ν σ law I hI,map_add,
    observe_derivative ν σ law J _ (hJ.interior A.i) (hJ.ordered A.i)]

end QINilpotent.PaperI.Powers

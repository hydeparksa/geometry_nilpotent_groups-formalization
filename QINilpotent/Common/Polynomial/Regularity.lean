module

public import QINilpotent.Common.Polynomial.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Polynomial maps are smooth and analytic. Values on one
neighbourhood determine them globally. -/
@[expose] public section
namespace QINilpotent
open Module

open Filter Topology
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}

theorem PolynomialMap.smooth (p : PolynomialMap f) : ContDiff ℝ ∞ f := by
  induction p with
  | const => exact contDiff_const
  | add _ _ h k => exact h.add k
  | factor l _ h => exact l.toContinuousLinearMap.contDiff.smul h

theorem PolynomialMap.analytic (p : PolynomialMap f) : AnalyticOnNhd ℝ f Set.univ := by
  intro x _
  induction p with
  | const => exact analyticAt_const
  | add _ _ h k => exact h.add k
  | factor l _ h => exact (l.toContinuousLinearMap.analyticAt x).smul h

theorem PolynomialMap.continuous (p : PolynomialMap f) : Continuous f := p.smooth.continuous

theorem PolynomialMap.global (p : PolynomialMap f) (q : PolynomialMap g) {x : E}
    (eq : f =ᶠ[𝓝 x] g) : f = g := p.analytic.eq_of_eventuallyEq q.analytic eq

end QINilpotent

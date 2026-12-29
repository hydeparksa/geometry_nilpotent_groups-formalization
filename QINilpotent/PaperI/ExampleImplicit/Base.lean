module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Smooth implicit solutions obtained from contractions. The fixed point is defined without choosing a Lipschitz bound in its type. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Implicit
open Module Set Filter Topology
open scoped ContDiff
open scoped NNReal
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def Small (f : E → E) := ∃ K : ℝ≥0, ContractingWith K f

open scoped Classical in
noncomputable def point (f : E → E) : E :=
  if h : Small f then h.choose_spec.fixedPoint f else 0

end QINilpotent.PaperI.Examples.Implicit

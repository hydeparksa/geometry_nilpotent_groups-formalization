module

public import QINilpotent.PaperI.TraceAdapt.Prices

/-! On spatial letters the strict incoming bound exceeds the length exponent, so bisection gives the required line estimate directly. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)

variable (z : Schedule (regularCost T E.D (costs E.u)))
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (m : CloseCosts σ tr.R B z)

include b m
theorem spatial_density (j : κ) :
    LineCost F.e (F.i (v (some j))) (z.d-1)
      (sample σ (Loops.E A.coordinates (tr.equations (some j)))) := by
  let h := tr.equations (some j)
  have I : Letter F.e σ _ (F.i (v (some j))) 1 :=
    b.letter tr.R.strong tr.R.P (some j)
  have hf := A.raw F v tr b
  have hp := A.adapted_pair F v tr b z m
  have hc := incoming_bound (A.adapted_cost F v tr z m) hp (total z) h I zero_lt_one
    (fun i => pair_arm I h hf zero_le_one zero_lt_one (hp i) (long z i))
  exact hc.line I (density_varies A.coordinates h).continuous
    (density_box h hf zero_le_one _) zero_lt_one z.cheap

end Plan

end QINilpotent.PaperI.Traces

module

public import QINilpotent.PaperI.TraceFirst.Ray

/-! Paper I §11, eq:firsttrace. All three one-sided spaces have power infimum at most half of one plus the mixed exponent. -/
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

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

structure Sides (B : Submodule ℝ U) (t : ℝ) : Prop where
  second : E.budget B (Traces.second T B) t
  third : E.budget B (Traces.third T B) t
  outer : E.budget B (Traces.outer T B) t

theorem firsttrace (le : radical T ≤ B) :
    max (E.exponent B (Traces.second T B)) (E.exponent B (Traces.third T B)) ≤
      (1+E.exponent B (mixed T B))/2 := by
  by_contra! h
  obtain ⟨a,r,h',v,hh,hv,hr,z⟩ := First.choose (E.nonneg _ _)
    (max_le (E.at_most_one _ _) (E.at_most_one _ _)) h
  obtain ⟨hb,hk⟩ := E.first_budget z le (E.above hh)
    (E.capped (le_max_left _ _) hv) (E.capped (le_max_right _ _) hv)
  have hn := (z.positive.trans z.gap).le
  exact (not_le_of_gt hr) (max_le (E.lower hn hb) (E.lower hn hk))

theorem sides (le : radical T ≤ B) (ht : (1+E.exponent B (mixed T B))/2 < t) :
    E.Sides B t := by
  have hh := (E.firsttrace le).trans_lt ht
  have hs := E.above ((le_max_left _ _).trans_lt hh)
  have hk := E.above ((le_max_right _ _).trans_lt hh)
  exact ⟨hs,hk,E.budget_outer hs hk⟩

end Source

end QINilpotent.PaperI.Traces

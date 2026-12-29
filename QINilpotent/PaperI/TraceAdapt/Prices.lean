module

public import QINilpotent.PaperI.TraceAdapt.Endpoint
public import QINilpotent.PaperI.TraceAdapt.Coordinates

/-! The adapted coordinates use two prices. The first is for incoming multipliers. The second pays both the corresponding pair and its time integral. -/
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


def multiplier : κ ⊕ ι → ℝ := Sum.elim (fun _ => z.p) (fun _ => z.t)
def partner : κ ⊕ ι → ℝ := Sum.elim (fun _ => z.c) (fun _ => z.q)

omit [Fintype κ] [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem total (j : κ ⊕ ι) : multiplier z j + partner z j ≤ z.d := by
  cases j
  · exact z.sum
  exact z.rest

omit [Fintype κ] [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem long (j : κ ⊕ ι) : 1 < partner z j := by
  cases j
  · exact z.cost
  exact lt_trans (by norm_num : (1:ℝ) < 3/2) z.other

include m

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] in
theorem adapted_cost :
    Measured σ tr.R A.coordinates (multiplier z) := by
  rintro (j|i)
  · exact m.common _ (A.coord_common j)
  exact m.regular _ (A.coord_regular i)

include b in
omit [IsProbabilityMeasure μ] in
theorem adapted_pair (j : κ ⊕ ι) : T.T (A.coordinates.e j) ∈ products σ tr.R (partner z j) := by
  rcases j with j|i
  · exact m.pair (A.marked j)
  have he := A.measured F v tr b
  refine pair_expand (Coordinates.frame f) _ (fun _ hx y => T.middle_zero hx _ _)
    (fun _ hy y => T.mem_common.mp hy _ _) ?_
  intro l k hh
  exact Submodule.subset_span ⟨_,_,_,_,rfl,he l,he k,(ordinary_pair f _ l k hh).trans z.other.le⟩

end Plan

end QINilpotent.PaperI.Traces

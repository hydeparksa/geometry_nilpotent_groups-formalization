module

public import QINilpotent.PaperI.TracePlan.Data

/-! Returning on a spanning family gives the intrinsic power. Return on the time letter also controls the mixed readings on the full list. -/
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

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

variable (gain : Gains F.e ν σ tr.R B (E.mark A.Z) s)
    (hs : 0 < s) (ht : s < 1)

include b hν gain hs ht tr

omit [Fintype ι] [FiniteDimensional ℝ U] in
theorem returned :
    E.Full B A.Z (mixed T B) s ∧ E.depth B A.Z ≤ s := by
  have full := E.run_full F v A.list tr b A.admissible
  have hm : E.Full B A.Z (mixed T B) s := by
    constructor
    · intro l hl
      refine intrinsic_span (sub_length (E.len l) (E.sub B)) (E.over B) E.C hs.le
        A.inside A.span fun j => ?_
      simpa only [weights,list,div_one] using
        E.run_high F v A.list tr b (some j) hs ht full hν (gain.rows l hl)
    intro l hl
    exact E.run_high F v A.list tr b none hs (by change s < 2; linarith)
      full hν (gain.rows l hl)
  have he : E.time A.Z ≤ s/2 := Height.le (by positivity)
    (E.run_high F v A.list tr b none hs (by change s < 2; linarith) full hν gain.time)
  exact ⟨hm,max_le (E.lower hs.le hm.spatial) (by linarith)⟩

end Plan

end QINilpotent.PaperI.Traces

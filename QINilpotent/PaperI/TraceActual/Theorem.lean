module

public import QINilpotent.PaperI.TraceActual.Area

/-! The full bilinear area is controlled on each letter at exactly the remaining height, including zero on time. -/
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

variable [IsProbabilityMeasure μ]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    (ν : Measure F.G) [IsHaarMeasure ν]

include b

theorem actual_area [FiniteDimensional ℝ U] (j : Option κ) (τ : U →ₗ[ℝ] Dual ℝ U) :
    Paid F.e ν σ μ (2-weights j)
      (fun g ω => τ (tr.R.f g ω) ((tr.B j).v (tr.R.P.shift g ω))) := by
  let c := finBasis ℝ U
  have he (i) : Paid F.e ν σ μ (2-weights j)
      (fun g ω => c.coord i (tr.R.f g ω) * τ (c i) ((tr.B j).v (tr.R.P.shift g ω))) := by
    rcases j with _|j
    · rw [weights,sub_self]
      exact A.temporal_area F v tr b ν _ _
    rw [weights,show (2:ℝ)-1 = 1 by norm_num]
    exact A.spatial_area F v tr b ν j _ _
  refine (Paid.all he).congr ?_
  intro g ω
  let y := (tr.B j).v (tr.R.P.shift g ω)
  simpa only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,
    LinearMap.flip_apply,y] using congrArg (τ.flip y) (c.sum_repr (tr.R.f g ω))

end Plan

end QINilpotent.PaperI.Traces

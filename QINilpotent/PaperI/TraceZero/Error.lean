module

public import QINilpotent.PaperI.TraceActual.Theorem
public import QINilpotent.PaperI.TraceAdapt.Temporal
public import QINilpotent.PaperI.TraceAdapt.Spatial

/-! The spatial error at the endpoint splits into a single stationary term, the full area, the integrated cubic density and two deterministic readings. -/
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

universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

include b FR zero hν


set_option maxHeartbeats 600000 in
theorem error_zero (j : κ) : Paid F.e ν σ μ 1 (tr.R.error (tr.B (some j))) := by
  let z := Schedule.choose E.strict.t_lt
  let h := tr.equations (some j)
  obtain ⟨_,_,t⟩ := b.shrinks F.H v
  obtain ⟨τ,terms⟩ := tr.terms
  have line := A.spatial_density F v tr b z (A.close_costs F v tr b FR zero z) j
  have inc : Paid F.e ν σ μ 1 (density A.coordinates tr.R (tr.B (some j))) :=
    .of_varies (density_varies _ h)
      (line.strict ν (stratifiedLaw F.H) _ (by linarith [z.strict] : z.d-1 < 1) _).high
  have area := A.actual_area F v tr b ν (some j) τ
  rw [weights,show (2:ℝ)-1 = 1 by norm_num] at area
  have hh := error_remainder h (terms (some j)) t (stratifiedLaw F.H) hν area inc zero_le_one
  refine (hh.add (A.paid_row F v tr b ν (τ.flip (tr.B (some j)).i + E.mark (A.list (some j))))).congr ?_
  intro g ω
  exact sub_add_cancel _ _

end Plan

end QINilpotent.PaperI.Traces

module

public import QINilpotent.PaperI.TracePositive.Equation
public import QINilpotent.PaperI.TracePlan.Return

/-! The positive-height contradiction first forces the mixed and temporal infima to vanish, then gives arbitrarily small positive powers on the full list. -/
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

include FR zero

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
section
variable [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
include b hν
theorem positive_gain (h : Margin (E.depth B A.Z) s) :
    Gains F.e ν σ tr.R B (E.mark A.Z) s :=
  heat_gain F v hν FR b tr.toSystem (A.raw F v tr b) A.marks_span A.trace
    (A.positive_equation F v tr b hν zero h)

end

set_option maxHeartbeats 600000 in
theorem positive_return (h : Margin (E.depth B A.Z) s) (ht : s < 1) :
    E.Full B A.Z (mixed T B) s ∧ E.depth B A.Z ≤ s := by
  let F := Geometry.Free.model (Option κ → ℝ) E.positive
  let v := Pi.basisFun ℝ (Option κ)
  obtain ⟨tr⟩ := E.trial F v A.list A.in_list
  let : MeasurableSpace F.L := borel F.L
  let : BorelSpace F.L := ⟨rfl⟩
  let : MeasurableSpace F.G := borel F.G
  let : BorelSpace F.G := ⟨rfl⟩
  have : LocallyCompactSpace F.G := F.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology F.G := F.e.exp.symm.secondCountableTopology
  let ν : Measure F.G := haar
  have hν := haar_log F.e F.D ν F.H.smooth
  have := haar_right F.e F.D ν F.H.smooth
  have := haar_inv F.e F.D ν F.H.smooth
  have b := weighted_letters F.substitution v weights (weights_positive (κ := κ))
  exact A.returned F v tr b hν (A.positive_gain F v tr b FR zero hν h) (A.positive h) ht

theorem depth_zero : E.depth B A.Z = 0 := by
  refine (E.depth_nonneg B A.Z).eq_or_lt.elim Eq.symm fun hd => False.elim ?_
  obtain ⟨s,hs,h⟩ := improve hd
  exact hs.not_ge (A.positive_return FR zero h (hs.trans_le (E.depth_le B A.derived))).2

theorem mixed_full (hs : 0 < s) : E.Full B A.Z (mixed T B) s := by
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hs zero_lt_one)
  have h : Margin (E.depth B A.Z) t := by rw [A.depth_zero FR zero]; exact .of_zero ht
  exact (A.positive_return FR zero h (lt_min_iff.mp ht').2).1.raise (lt_min_iff.mp ht').1.le

end Plan

end QINilpotent.PaperI.Traces

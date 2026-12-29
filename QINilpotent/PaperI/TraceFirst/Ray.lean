module

public import QINilpotent.PaperI.TraceFirst.List

/-! Both one-sided row spaces are controlled on the same physical subgroup. Three letters suffice for each pair of readings. -/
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
    {a h m : ℝ} (z : First.Scales a r h m) (le : radical T ≤ B)
    (mixed : E.budget B (Traces.mixed T B) h)
    (second : E.budget B (Traces.second T B) m)
    (third : E.budget B (Traces.third T B) m)

include z le mixed second third
set_option maxHeartbeats 600000 in
theorem first_ray {x : U} (hx : x ∈ B) (y : U) (hZ : Z ∈ E.N) (hm : E.P Z ∈ B) :
    RayPower e (costs E.u ((T.T x).flip y)) Z r ∧
    RayPower e (costs E.u ((T.T y).flip x)) Z r := by
  obtain ⟨I,hI,hx'⟩ := E.onto x
  obtain ⟨J,hJ,hy'⟩ := E.onto y
  let L₀ : Option Bool → L := fun j => j.elim J (fun b => cond b Z I)
  have hL : ∀ j, L₀ j ∈ E.N := by
    rintro (_|(_|_)); exact hJ; exact hI; exact hZ
  have inside : ∀ j, E.P (L₀ (some j)) ∈ B := by
    rintro (_|_)
    · exact (show E.P I ∈ B by rwa [hx'])
    exact hm
  let F := Geometry.Free.model (Option Bool → ℝ) E.positive
  let v := Pi.basisFun ℝ (Option Bool)
  obtain ⟨tr⟩ := E.trial F v L₀ hL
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
  have hp (j : Option Bool) : 0 < First.scale a j := by cases j; exact z.positive; exact zero_lt_one
  have b := weighted_letters F.substitution v _ hp
  have hh := E.first_list F v L₀ tr z b le hL inside mixed second third hν
  change RayPower e (costs E.u ((T.T (E.P I)).flip (E.P J))) Z r ∧
    RayPower e (costs E.u ((T.T (E.P J)).flip (E.P I))) Z r at hh
  rwa [hx',hy'] at hh

theorem first_budget : E.budget B (Traces.second T B) r ∧ E.budget B (Traces.third T B) r := by
  have hr := (z.positive.trans z.gap).le
  constructor
  · apply E.budget_span hr
    rintro _ ⟨x,hx,y,rfl⟩
    exact E.ordinary_intrinsic hr fun Z hZ hm =>
      (E.first_ray z le mixed second third hx y hZ hm).1
  apply E.budget_span hr
  rintro _ ⟨x,y,hy,rfl⟩
  exact E.ordinary_intrinsic hr fun Z hZ hm =>
    (E.first_ray z le mixed second third hy x hZ hm).2

end Source

end QINilpotent.PaperI.Traces

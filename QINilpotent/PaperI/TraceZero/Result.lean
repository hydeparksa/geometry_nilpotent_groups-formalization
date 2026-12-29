module

public import QINilpotent.PaperI.TraceZero.Primitive

/-! Collect the strict, one-sided and measured powers together with the primitive on the original subgroup. -/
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
universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)

variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]

variable (A : Plan E B κ)
include A FR zero

set_option maxHeartbeats 600000 in
theorem Plan.result : Result T B S (E.J B) E.u (costs E.u) := by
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
  have hd := A.depth_zero FR zero
  have hh (s : ℝ) (hs : 1/2 < s) : E.Sides B s :=
    E.sides A.le (by linarith [E.mixed_le B A.Z])
  obtain ⟨t,ht,ht'⟩ := exists_between E.strict.t_lt
  exact ⟨fun _ hl => A.primitive F v tr b FR zero hν hl,
    ⟨t,E.strict.whole.1.trans ht.le,ht',fun l hl => (E.regular ht l hl).restrict (E.sub B)⟩,
    fun l hl s hs => (hh s hs).second l hl,fun l hl s hs => (hh s hs).third l hl,
    fun l hl s hs => (hh s hs).outer l hl,
    fun l hl s hs => (E.time1 A.le A.derived (by linarith : (3+E.depth B A.Z)/4 < s)).spatial l hl⟩

end QINilpotent.PaperI.Traces

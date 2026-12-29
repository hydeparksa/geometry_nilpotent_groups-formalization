module

public import QINilpotent.PaperI.OrderedPhysical.Exclusion

/-! The two equal lists yield the scalar diagonal form. No positive
dimension or nonzero missing block is assumed. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}

namespace Data
variable (b : Data C S F f k)
    [FiniteDimensional ℝ U] [IsProbabilityMeasure μ]
    (realise : b.Represents Bool)

include realise


theorem available (localSys : b.Represents (LocalIndex F)) : ∀ j, Available F j := by
  let α := LocalIndex F
  let W := b.model α
  let : MeasurableSpace W.L := borel W.L
  let : BorelSpace W.L := ⟨rfl⟩
  let : MeasurableSpace W.G := borel W.G
  let : BorelSpace W.G := ⟨rfl⟩
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology W.G := W.e.exp.symm.secondCountableTopology
  let ν : Measure W.G := haar
  have hν := haar_log W.e W.D ν W.H.smooth
  have := haar_right W.e W.D ν W.H.smooth
  have := haar_inv W.e W.D ν W.H.smooth
  have list := weighted_letters W.substitution (basis α) (fun _ => 1) (fun _ => zero_lt_one)
  let A := localList F
  obtain ⟨sys⟩ := localSys A.mark
  exact Ordered.available W.H (basis α) sys hν list b.red (b.input realise A.mark)
    (b.exclusion sys hν list A.y A.unit_eq)

theorem distinct (all : ∀ j, Available F j)
    (pureSys : ∀ r : ι, b.Represents (PureIndex r)) : DistinctZero F := by
  intro j l r ne nl nj
  let α := PureIndex r
  let W := b.model α
  let : MeasurableSpace W.L := borel W.L
  let : BorelSpace W.L := ⟨rfl⟩
  let : MeasurableSpace W.G := borel W.G
  let : BorelSpace W.G := ⟨rfl⟩
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology W.G := W.e.exp.symm.secondCountableTopology
  let ν : Measure W.G := haar
  have hν := haar_log W.e W.D ν W.H.smooth
  have := haar_right W.e W.D ν W.H.smooth
  have := haar_inv W.e W.D ν W.H.smooth
  have list := weighted_letters W.substitution (basis α) (fun _ => 1) (fun _ => zero_lt_one)
  let m := pureMarks F r
  obtain ⟨sys⟩ := pureSys r m
  exact Ordered.distinct W.H (basis α) sys hν list b.red (b.input realise m) all
    (pure_mark F r) (b.exclusion sys hν list (pureList r).y rfl) j l ne nl nj

theorem form (localSys : b.Represents (LocalIndex F))
    (pureSys : ∀ r : ι, b.Represents (PureIndex r)) :
    Nonempty (Diagonal T ι) ∧ radical T = T.first := by
  have all := b.available realise localSys
  exact ⟨⟨normal F b.red all (b.distinct realise all pureSys)⟩, radical_eq F b.red all⟩

end Data

end Ordered

end QINilpotent.PaperI

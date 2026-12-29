module

public import QINilpotent.PaperI.OrderedPhysical.Line

/-! Read a missing matrix entry over a passive square and transfer the
bound back to the physical direction. -/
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


theorem missing (l : Have F) (j r : Miss F) :
    RayPower e (fun g p => size p (f (slot T (F.e j) (F.e r)) g))
      (b.lift (square F l)) (1/2) := by
  let W := b.model Bool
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
  let m : Bool → U := fun a => if a then F.e r else square F l
  obtain ⟨sys⟩ := realise m
  have list := weighted_letters W.substitution (basis Bool) (lengths (1/2))
    (fun j => by cases j <;> rw [lengths] <;> norm_num)
  apply (b.power m false _ _).mp
  have rad : m false ∈ radical T := square_radical F _
  exact read_missing W.H (basis Bool) sys hν list (b.raw_rows m)
    b.red b.half b.third
    (fun n => (b.power m false _ _).mpr (b.passive _ rad n))
    (fun n => (b.power m true _ _).mpr (b.regular _ _))
    (fun x hx d hd => (b.power m false _ _).mpr (b.measured _ rad _ hx _ hd))
    l rfl j r rfl

theorem input {α : Type*} [Fintype α] (m : α → U) :
    Input F (b.model α).e b.vector m (b.rows m) b.t b.s where
  raw := b.raw_rows m
  half := b.half
  third := b.third
  regular a j := (b.power m a _ _).mpr (b.regular _ _)
  passive a ha j := (b.power m a _ _).mpr (b.passive _ ha _)
  line a l _ _ low up lt self orig := (b.power m a _ _).mpr
    (b.line realise _ _ low up lt ((b.power m a _ _).mp self) ((b.power m a _ _).mp orig))
  missing a l ha j r := by
    apply (b.power m a _ _).mpr
    rw [ha]
    exact b.missing realise l j r

end Data

end Ordered

end QINilpotent.PaperI

module

public import QINilpotent.PaperI.OrderedPhysical.Data

/-! Read a passive coordinate on its own two-letter free list. The
derivative prices on this list come from the physical rays. -/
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


theorem line (x : U) (l : Have F) {q w : ℝ} (low : 2/3 ≤ q) (up : q ≤ 3/4)
    (lt : w < 2*q-1)
    (self : RayPower e (fun g p => size p (f (F.x l) g)) (b.lift x) w)
    (orig : RayPower e (fun g p => size p (f (slot T (F.e l) x) g)) (b.lift x) w) :
    RayPower e (fun g p => size p (f (diagRead F l) g)) (b.lift x) q := by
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
  let m : Bool → U := fun a => if a then F.e l else x
  obtain ⟨sys⟩ := realise m
  have list := weighted_letters W.substitution (basis Bool) (lengths q)
    (fun j => by cases j <;> rw [lengths] <;> linarith)
  apply (b.power m false _ _).mp
  exact read_line W.H (basis Bool) sys hν low up list (b.raw_rows m)
    b.red b.nonneg b.half
    (fun a j => (b.power m a _ _).mpr (b.regular _ _)) l rfl lt
    ((b.power m false _ _).mpr self) ((b.power m false _ _).mpr orig)

end Data

end Ordered

end QINilpotent.PaperI

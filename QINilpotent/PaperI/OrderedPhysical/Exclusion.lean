module

public import QINilpotent.PaperI.OrderedPhysical.Block

/-! A high coordinate on the free list would give a primitive on the
physical Y direction. This is precisely where transport is used. -/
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
    {α : Type*} [Fintype α] {m : α → U} (sys : b.Comparison m)
    [MeasurableSpace (b.model α).G] [BorelSpace (b.model α).G]
    {ν : Measure (b.model α).G} [IsHaarMeasure ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [MeasurableSpace (b.model α).L] [BorelSpace (b.model α).L]
    (hν : IsAddHaarMeasure (ν.map (b.model α).e.exp.symm))
    {σ : DyadicLaw (b.model α).G} (list : Letters σ (b.model α).e b.vector (fun _ => 1))

include sys hν list
omit [FiniteDimensional ℝ U] in
theorem exclusion (y : α) (hy : m y = F.d) (j : ι) :
    ¬High (Square μ) (ν.map (b.model α).e.exp.symm)
      (sys.R.source (b.model α).e ν σ (F.x j)) := by
  intro test
  obtain ⟨p,hp,eq⟩ := primitive (b.model α).H (basis α) sys hν list (b.raw_rows m) _ test
  refine b.exclude j ⟨p,hp,fun t => ?_⟩
  let g := (b.model α).e.exp (t • b.vector y)
  have he : b.hom m g = e.exp (t • b.lift F.d) := by
    rw [← hy]
    exact (b.model α).letter C b.step (basis α) (b.lift ∘ m) y t
  rw [← he]
  exact eq g

end Data

end Ordered

end QINilpotent.PaperI

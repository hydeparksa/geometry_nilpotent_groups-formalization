module

public import QINilpotent.PaperI.ExteriorPair.Test
public import QINilpotent.PaperI.OrderedReader.Arms
public import QINilpotent.PaperI.OrderedRay.Space

/-! The two pure squares on an original arm and a reading arm yield a
new power on the original direction. Only the single bracket row is
read, before applying positive return. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι) (j : ι)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : Bool → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] {x p a r z : ℝ} (ha : a ≤ 1) (hz : 0 < z)
    (hz' : z < 1) (hd : 1 ≤ a+z) (lt : x+p < a+z)
    (list : Letters σ e (fun j => i (v j)) (lengths a))
    (raw : RawRows e (fun j => i (v j)) u)
    (hx : ∀ l, Ray e u (i (v l)) (A.x j) (x/lengths a l))
    (hp : ∀ l, Ray e u (i (v l)) (A.p j) (p/lengths a l))
    (zero : m false ∈ both A j)
    (fresh : Ray e u (i (v true)) (slot T (A.e j) (m true)) r)
    (small : a*r < z)

include H sys hν ha hz hz' hd lt list raw hx hp zero fresh small

theorem read :
    Ray e u (i (v false)) (slot T (A.e j) (m true)) z := by
  have len (l : Bool) : lengths a l ≤ 1 := by cases l; exact le_rfl; exact ha
  have le (l : Bool) : lengths a l ≤ a+z := (len l).trans hd
  have sq (l : Bool) : High (Square μ) (ν.map e.exp.symm)
      (letter H v l (atHeight (a+z-lengths a l) (sys.R.source e ν σ (slot T (A.e j) (m l))))) := by
    cases l
    · rw [slot_zero A j zero,map_zero,show atHeight (a+z-lengths a false) (0 : Family e μ) = 0
        from map_zero (heightMap _ _ _),map_zero]
      exact High.zero (squareCosts μ) _
    exact Ordered.fresh H v sys list ν true fresh
      (by change a*r < a+z-a; linarith)
  have E := read_high H v sys hν A.coordinates list (fit A j v list raw le hx hp)
    le _ (fits_pair A j lt) sq true
  rw [lengths,add_sub_cancel_left] at E
  exact back_unit H v sys hν list raw len hz hz' E false rfl

end Exterior

end QINilpotent.PaperI

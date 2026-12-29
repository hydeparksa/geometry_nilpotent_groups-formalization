module

public import QINilpotent.PaperI.OrderedDescent.Available
public import QINilpotent.PaperI.OrderedDescent.Distinct
public import QINilpotent.PaperI.ReturnWindow.Endpoint

/-! At zero the return theorem gives a common primitive. Restricting it
to the line over the definite form is sufficient for exclusion. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype α]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (raw : RawRows e (fun j => i (v j)) u)
include H sys hν list raw

theorem primitive (l : Dual ℝ U)
    (test : High (Square μ) (ν.map e.exp.symm) (sys.R.source e ν σ l)) :
    ∃ x : Hilbert μ, PolyMoments μ x ∧ ∀ g, u l g = S.T g x - x := by
  have box : BoxCost 1 (sample σ (sys.R.row l)) :=
    sys.row_box H v list l fun r => ⟨1,by norm_num,raw l r⟩
  rw [← sys.rows l]
  exact Returns.primitive hν H v list (sys.R.regular l).continuous
    (sys.R.row_add l) box (fun j => (sys.equations j).row_velocity l)
    (fun j => sys.centred j l) sys.R.strong sys.R.P test

end Ordered

end QINilpotent.PaperI

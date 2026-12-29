module

public import QINilpotent.PaperI.TransportEqual.Commute

/-! Exclusion with complex coefficients by projection to the real regular rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : Type*} [Fintype α] [FiniteDimensional ℝ L]
    (H : Stratified e δ i c) (v : Basis α ℝ V)
    {σ : DyadicLaw G} {a : α → ℝ} {S : Action G (Hilbert μ)}
    {f : Dual ℝ U → G → Hilbert μ} {m : α → U} {s b : ℝ}
    (sys : Powers.System S e (fun j => i (v j)) m T f)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (bounds : ListBounds T e (fun j => i (v j)) (fun _ => 1) f s b)
    (red : Reduced T) (le : s ≤ b) (lt : s+b < 1)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
variable {d : U} (hd : Definite T d) (mr : ∀ j, m j ∈ radical T)
    {Y : α} (hy : m Y = d) {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)

include H sys list hν
omit [SFinite ν] [FiniteDimensional ℝ U] in
theorem complex_exclude (Y : α) (raw : RawRows e (fun j => i (v j)) f)
    (zero : ExcludeLine e S T (i (v Y)) f)
    (x : ComplexPair (Dual ℝ U)) (off : ∀ z, x.part z ∈ (radical T).dualAnnihilator)
    (high : (sys.R.source e ν σ).comp x.part ∈
      complexHigh e μ (ν.map e.exp.symm) (squareCosts μ)) :
    x = 0 := by
  apply ComplexPair.ext
  intro z
  exact equal_exclude H v sys list hν Y raw zero _ (off z) (high z)

end QINilpotent.PaperI.Transport

module

public import QINilpotent.PaperI.TransportEqual.Observe
public import QINilpotent.PaperI.OrderedRay.Return

/-! On an equal-length list a fresh derivative on the positive letter determines the cost of the same regular row on every other letter. -/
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
    (red : Reduced T) (le : s ≤ b) {r : ℝ} (hr : 0 ≤ r) (lt : s+b < 1+r)
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
variable {d : U} (hd : Definite T d) (mr : ∀ j, m j ∈ radical T)
    {Y : α} (hy : m Y = d) {l : Dual ℝ U} (hl : l ∈ (radical T).dualAnnihilator)

include H sys list bounds red le lt hν hd mr hy hl

theorem equal_improve (hr' : 0 < r) (hr'' : r < 1)
    {a : ℝ} (ha : a < r) (h : RayPower e (rowSize f l) (i (v Y)) a) (j : α) :
    RayPower e (rowSize f l) (i (v j)) r := by
  obtain ⟨P⟩ := representatives T
  obtain ⟨K,q⟩ := equal_equation H v sys list bounds red le hr'.le lt hν P
  have der := Ordered.fresh H v sys list ν Y (l := l) h
    (by simpa only [one_mul] using ha : (1:ℝ)*a < r)
  have he := q.eliminate hd red mr hy hl der
  exact Ordered.back_unit H v sys hν list bounds.raw (fun _ => le_rfl) hr' hr'' he j rfl

end QINilpotent.PaperI.Transport

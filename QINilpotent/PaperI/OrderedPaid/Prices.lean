module

public import QINilpotent.PaperI.OrderedPaid.Second
public import QINilpotent.PaperI.OrderedLocal.Recover
public import QINilpotent.PaperI.OrderedPure.Recover

/-! Power bounds in a frame. A bound on every letter pays both costs
of the corresponding observation. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U ι α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι} [Fintype α]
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

abbrev Ray (e : ExpChart G L) (u : Dual ℝ U → G → Hilbert μ) (X : L)
    (l : Dual ℝ U) (s : ℝ) :=
  RayPower e (fun g r => size r (u l g)) X s

structure Prices.Fit (p : Prices F) (e : ExpChart G L) (u : Dual ℝ U → G → Hilbert μ)
    (X : L) : Prop where
  regular : ∀ j, Ray e u X (F.x j) (p.regular j)
  block : ∀ j, Ray e u X (read F j) p.block
  line : ∀ l, Ray e u X (diagRead F l) (p.line l)

omit [Fintype α] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Prices.Fit.component {p : Prices F} {X : L} (h : p.Fit e u X)
    (k : Components F) : Ray e u X (readings F k) (p.cost k) := by
  rcases k with j|j|j
  · exact h.regular j
  · exact h.block j
  · exact h.line j

variable [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (red : Reduced T) {p : Prices F} (fit : ∀ j, p.Fit e u (i (v j)))
    {h : ℝ} (hh : 0 ≤ h) (rr : ∀ j k, p.regular j + p.regular k < 1+h)
include H list red fit hν hh rr

theorem line (l : Have F) (own : p.regular l + p.line l < 1+h) (j : α) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v j (observe ν σ e (1+h) (sys.R.second (F.e l))) -
        atHeight h (sys.R.source e ν σ (slot T (F.e l) (m j)))) := by
  have E := first H v sys hν (coordinates F red) (p := p.cost) list
    (fun k j => by rw [div_one]; exact (fit j).component k)
    j (F.e l) (show (1:ℝ) ≤ 1+h by linarith) (p.line_some red l rr own)
  rwa [show (1:ℝ)+h-1 = h by ring] at E

end Ordered

end QINilpotent.PaperI

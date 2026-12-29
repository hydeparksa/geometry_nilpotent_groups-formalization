module

public import QINilpotent.PaperI.OrderedPaid.Prices

/-! The two ordered systems at a fixed height. In the first system the
linear terms are paid at height zero as well. In the second the price
on the omitted line is immaterial. -/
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
    [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] (list : Letters σ e (fun j => i (v j)) (fun _ => 1))
    (red : Reduced T) {p : Prices F} (fit : ∀ j, p.Fit e u (i (v j)))
    {h : ℝ} (hh : 0 ≤ h) (rr : ∀ j k, p.regular j + p.regular k < 1+h)
include H list red fit hν hh rr

theorem localRows {A : FrameList F α}
    (sys : Powers.System S e (fun j => i (v j)) A.mark T u)
    (raw : RawRows e (fun j => i (v j)) u)
    (rb : ∀ j, p.regular j + p.block < 1+h)
    (own : ∀ l : Have F, p.regular l + p.line l < 1+h)
    (length : ∀ k, p.cost k < 1+h)
    (three : ∀ j k l, p.regular j + p.regular k + p.cost l < 2+h) :
    LocalRows H v (ν.map e.exp.symm) A
      ((heightMap e μ h).comp (sys.R.source e ν σ))
      (fun l => observe ν σ e (1+h) (sys.R.second (F.e l)))
      (observe ν σ e (2+h) sys.R.third) := by
  constructor
  · exact fun l j => line H v sys hν list red fit hh rr l (own l) j
  intro j k
  exact second H v sys hν (coordinates F red) (p := p.cost) list
    (fun l a => (fit a).component l) hh raw length (p.cubic red three)
    j k (p.middle red A j rr rb)

theorem pureRows {r : ι} {A : PureList r α}
    (sys : Powers.System S e (fun j => i (v j)) m T u)
    (all : ∀ j, Available F j) (mark : A.mark F m)
    (own : ∀ l : Rest r, p.regular l + p.line ⟨l,all _⟩ < 1+h) :
    Pure H v (ν.map e.exp.symm) F A
      (fun j => atHeight h (sys.R.source e ν σ (F.x j)))
      (fun l => observe ν σ e (1+h) (sys.R.second (F.e l))) := by
  exact pure_of_rows (Z := (heightMap e μ h).comp (sys.R.source e ν σ)) all mark
    fun l j => line H v sys hν list red fit hh rr ⟨l,all _⟩ (own l) j

end Ordered

end QINilpotent.PaperI

module

public import QINilpotent.PaperI.OrderedPaid.Prices
public import QINilpotent.PaperI.AreaOscillation.Power
public import QINilpotent.PaperI.PowerReturn.Power
public import QINilpotent.PaperI.EstimateCharacter.Powers

/-! On a distinguished arm we differentiate a fresh estimate. On the
other arms the return theorem reads back the new power. The equality
case of a full-length derivative uses the stationary shift estimate. -/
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
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (list : Letters σ e (fun j => i (v j)) a)
    {l : Dual ℝ U} {s d : ℝ}

include H list

omit [ν.IsInvInvariant] [BorelSpace L] [FiniteDimensional ℝ L] [Fintype α] in
theorem fresh (ν : Measure G) [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    (j : α) (h : Ray e u (i (v j)) l s) (lt : a j * s < d) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v j (atHeight d (sys.R.source e ν σ l))) := by
  rw [Ray,← sys.rows l] at h
  exact ray_derivative ν _ (stratifiedLaw H) (list.letter sys.R.strong sys.R.P j)
    (sys.R.regular l) (sys.R.row_add l) h lt

include hν

omit [SFinite ν] in
theorem own (j : α) (l : Dual ℝ U) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v j (atHeight (a j) (sys.R.source e ν σ l))) :=
  sys.differentiated H v hν list l j

omit [SFinite ν] in
theorem back (raw : RawRows e (fun j => i (v j)) u) (len : ∀ j, a j ≤ 1)
    (hs : 0 < s) (h : High (Square μ) (ν.map e.exp.symm) (atHeight s (sys.R.source e ν σ l)))
    (j : α) (hj : s < a j) : Ray e u (i (v j)) l (s/a j) := by
  have box : BoxCost 1 (sample σ (sys.R.row l)) :=
    sys.row_box H v list l fun r => ⟨1,by rw [mul_one]; exact len r,raw l r⟩
  exact (sys.power H v list hν box hs (high_bounded h) j hj).1

omit [SFinite ν] in
theorem back_unit (raw : RawRows e (fun j => i (v j)) u) (len : ∀ j, a j ≤ 1)
    (hs : 0 < s) (lt : s < 1)
    (h : High (Square μ) (ν.map e.exp.symm) (atHeight s (sys.R.source e ν σ l)))
    (j : α) (hj : a j = 1) : Ray e u (i (v j)) l s := by
  simpa only [hj,div_one] using back H v sys hν list raw len hs h j (hj.symm ▸ lt)

end Ordered

end QINilpotent.PaperI

module

public import QINilpotent.PaperI.OrderedPaid.First
public import QINilpotent.PaperI.PowerCosts.Linear
public import QINilpotent.PaperI.HessianUnit.Theorem

/-! Ray bounds on the letters give simultaneous incoming and fresh
bounds. Hence one differentiation exposes a marked row. -/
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
    {κ : Type*} [Fintype κ] (b : Coordinates T κ) {p : κ → ℝ}
    (list : Letters σ e (fun j => i (v j)) a)
    (fit : ∀ k j, RayPower e (fun g r => size r (u (b.r k) g)) (i (v j)) (p k / a j))

include H list fit

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    [IsProbabilityMeasure μ] in
theorem arm (k : κ) (j : α) : RowBound sys.R e σ (i (v j)) (a j) (b.r k) (p k) where
  box := sys.row_box H v list _ fun n =>
    ⟨_,(mul_div_cancel₀ _ (list.positive n).ne').le,fit k n⟩
  ray := by rw [sys.rows]; exact fit k j

include hν

theorem first [FiniteDimensional ℝ U] {d : ℝ} (j : α) (x : U) (le : a j ≤ d)
    (active : ∀ k l, T.T x (b.e k) (b.e l) ≠ 0 → p k + p l < d) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v j (observe ν σ e d (sys.R.second x)) -
        atHeight (d-a j) (sys.R.source e ν σ (slot T x (m j)))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  rw [← sys.marks]
  exact first_paid b (list.letter sys.R.strong sys.R.P j) (sys.equations j)
    sh (stratifiedLaw H) hν (fun k => arm H v sys b list fit k j) (list.positive j) le x active

theorem interior {d : ℝ} (j k : α) (le : a k ≤ d)
    (active : ∀ l r, T.T (b.e l) (b.e r) (m j) ≠ 0 → p l + p r < d) :
    High (Square μ) (ν.map e.exp.symm)
      (observe ν σ e (d-a k) ((sys.equations k).interior (sys.B j).i) +
        atHeight (d-a k) (sys.R.source e ν σ (slot T (m j) (m k)))) := by
  obtain ⟨_,_,sh⟩ := list.shrinks H v
  rw [sys.marks,← sys.marks k]
  exact interior_paid b (list.letter sys.R.strong sys.R.P k) (sys.equations k)
    sh (stratifiedLaw H) hν (fun l => arm H v sys b list fit l k) (list.positive k) le _ active

end Ordered

end QINilpotent.PaperI

module

public import QINilpotent.PaperI.ExteriorPair.Price
public import QINilpotent.PaperI.OrderedReader.Powers

/-! The second reading on a weighted list with an arbitrary number of
letters. Both incoming estimates are taken in units of the whole list. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {U ι α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι) (j : ι) [Fintype α]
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
    {x p d : ℝ} (list : Letters σ e (fun j => i (v j)) a)
    (raw : RawRows e (fun j => i (v j)) u) (le : ∀ l, a l ≤ d)
    (hx : ∀ l, Ray e u (i (v l)) (A.x j) (x/a l))
    (hp : ∀ l, Ray e u (i (v l)) (A.p j) (p/a l))

include list raw le hx hp

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [IsTopologicalGroup G] [Fintype α] in
theorem fit (k : ι ⊕ ι) (l : α) :
    Ray e u (i (v l)) (A.coordinates.r k) (price j x p d k / a l) := by
  have full : 1 ≤ d/a l := (one_le_div (list.positive l)).mpr (le l)
  rcases k with k|k
  · by_cases eq : k = j
    · subst k
      simp [price]
      exact hx l
    exact (raw (A.x k) l).raise (by simpa only [price,Sum.elim_inl,ite_eq_right eq])
  by_cases eq : k = j
  · subst k
    simp [price]
    exact hp l
  exact (raw (A.p k) l).raise (by simpa only [price,Sum.elim_inr,ite_eq_right eq])

include H hν

theorem first [FiniteDimensional ℝ U] (lt : x+p < d) (l : α) :
    High (Square μ) (ν.map e.exp.symm)
      (letter H v l (observe ν σ e d (sys.R.second (A.e j))) -
        atHeight (d-a l) (sys.R.source e ν σ (slot T (A.e j) (m l)))) :=
  Ordered.first H v sys hν A.coordinates list (fit A j v list raw le hx hp) l _
    (le l) (fits_pair A j lt)

end Exterior

end QINilpotent.PaperI

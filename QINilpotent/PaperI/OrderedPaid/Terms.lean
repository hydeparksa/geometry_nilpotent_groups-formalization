module

public import QINilpotent.PaperI.OrderedPaid.Expansion

/-! Area and cubic bounds on a marked arm, with the stationary
replacement at exact equality included in the area estimate. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U κ : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype κ] (b : Coordinates T κ)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {a d : ℝ} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {B : Coefficients Ω U}
    (I : Letter e σ S X a) (E : Equations R e X B)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    {p : κ → ℝ} (cost : ∀ j, RowBound R e σ X a (b.r j) (p j))
    (ha : 0 < a) (le : a ≤ d)

include I E law cost ha

include t hν le in
theorem right_paid (x : U) (active : ∀ i j, T.T x (b.e i) (b.e j) ≠ 0 → p i + p j < d) :
    Paid e ν σ μ (d-a)
      (fun g ω => T.T x (R.f g ω) (B.v (R.P.shift g ω))) := by
  have term (i j : κ) := Paid.active (e := e) (ν := ν) (σ := σ) (μ := μ) (d := d-a)
    (LinearMap.id : Dual ℝ ℝ) (T.T x (b.e i) (b.e j)) fun ne =>
      (cost i).area I E t law hν (cost j) ha le (active i j ne)
  refine (Paid.all fun i => Paid.all (term i)).congr fun g ω => ?_
  exact (expand_right b _ _ _).symm

include t hν le in
theorem middle_paid (x : U) (active : ∀ i j, T.T (b.e i) (b.e j) x ≠ 0 → p i + p j < d) :
    Paid e ν σ μ (d-a)
      (fun g ω => T.T (R.f g ω) (B.v (R.P.shift g ω)) x) := by
  have term (i j : κ) := Paid.active (e := e) (ν := ν) (σ := σ) (μ := μ) (d := d-a)
    (LinearMap.id : Dual ℝ ℝ) (T.T (b.e i) (b.e j) x) fun ne =>
      (cost i).area I E t law hν (cost j) ha le (active i j ne)
  refine (Paid.all fun i => Paid.all (term i)).congr fun g ω => ?_
  exact (expand_left b _ _ _).symm

omit [ν.IsInvInvariant] [BorelSpace L] [FiniteDimensional ℝ L] in
theorem cubic_paid (lt : a < d) (length : ∀ i, p i + a < d)
    (active : ∀ i j k, T.T (b.e i) (b.e j) (b.e k) ≠ 0 → p i + p j + p k < d) :
    Paid e ν σ μ (d-a)
      (fun g ω => T.T (R.f g ω) (R.f g ω) (B.v (R.P.shift g ω))) := by
  have term (i j k : κ) := Paid.active (e := e) (ν := ν) (σ := σ) (μ := μ) (d := d-a)
    (LinearMap.id : Dual ℝ ℝ) (T.T (b.e i) (b.e j) (b.e k)) fun ne =>
      (cost i).cubic I E ν law (cost j) (cost k) ha lt (length i) (length j) (active i j k ne)
  refine (Paid.all fun i => Paid.all fun j => Paid.all (term i j)).congr fun g ω => ?_
  exact (expand_three b _ _ _).symm

end Ordered

end QINilpotent.PaperI

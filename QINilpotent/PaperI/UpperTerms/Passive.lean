module

public import QINilpotent.PaperI.UpperTerms.Lower

/-! The passive estimates can be taken at fixed exponents. A regular reading costs a third and a passive reading at most three quarters. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {X : L} {a d : ℝ} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U}
    (I : Letter e σ S X a) (E : Equations R e X B)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [FiniteDimensional ℝ U] {s r b : ℝ}
    (ha : 0 < a) (le : a ≤ d)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)
    {τ : U →ₗ[ℝ] Dual ℝ U} (j : Loops.SplitLinear μ T B 0 τ)

noncomputable def passiveCost {ι : Type*} : ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => 1/3) (fun _ => 3/4)

omit [Fintype ι] [DecidableEq ι] in
theorem passive_le (i : ι ⊕ ι) : passiveCost i ≤ 3/4 := by
  cases i <;> norm_num [passiveCost]

omit [FiniteDimensional ℝ U] in
theorem active_left (i : ι ⊕ ι) {x y : U} (h : T.T (A.coordinates.e i) x y ≠ 0) :
    passiveCost i = 1/3 := by
  rcases i with i|i
  · rfl
  exact (h (T.mem_first.mp (A.s_mem i) x y)).elim

variable (rows : ∀ i, RowBound R e σ X a (A.coordinates.r i) (passiveCost i))
    (short : a ≤ 1) (high : 11/6 < d)
include rows short high

omit [ν.IsInvInvariant] [BorelSpace L] [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
include I E law ha in
theorem passive_cubic :
    Paid e ν σ μ (d-a) (fun g ω => T.T (R.f g ω) (R.f g ω) (B.v (R.P.shift g ω))) := by
  apply cubic_paid A.coordinates I E law rows ha (by linarith)
  · intro i
    linarith [passive_le i]
  intro i j k ne
  linarith [active_left A i ne,passive_le j,passive_le k]

omit [ν.IsInvInvariant] [BorelSpace L] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [SFinite ν] [ν.IsMulRightInvariant] in
theorem passive_quadratic (z : U) (hz : z ∈ T.first) :
    Paid e ν σ μ (d-a) (fun g ω => T.T (R.f g ω) (R.f g ω) z) := by
  have measured : Loops.Measured σ R A.coordinates passiveCost := fun i => (rows i).box
  refine Loops.paid_quadratic measured z (u := 2/3) ?_ (by linarith)
  intro i k ne
  have rev : T.T (A.coordinates.e k) (A.coordinates.e i) z ≠ 0 := by
    intro he
    have H := T.cyclic (A.coordinates.e i) (A.coordinates.e k) z
    rw [T.mem_first.mp hz, T.skew (A.coordinates.e k),he,neg_zero,add_zero,add_zero] at H
    exact ne H
  rw [active_left A i ne,active_left A k rev]
  norm_num

end QINilpotent.PaperI.Upper

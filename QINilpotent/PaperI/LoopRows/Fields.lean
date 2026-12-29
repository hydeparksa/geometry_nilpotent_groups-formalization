module

public import QINilpotent.PaperI.LoopRows.Coordinates
public import QINilpotent.PaperI.AreaStationary.Theorem
public import QINilpotent.PaperI.HessianRows.Increment

/-! The unmarked second velocity and the two terms in the density E. We expand the linear part with the same coordinates used to estimate it. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (b : Coordinates T ι) (h : Equations R e X A)

noncomputable def unmarked (R : Potential S T) (A : Coefficients Ω U) (x : U) (g : G) (ω : Ω) :=
  let η := R.P.shift g ω
  A.lower x η + T.T x (R.f g ω) ((1/2 : ℝ) • A.v η)

noncomputable def density (b : Coordinates T ι) (R : Potential S T) (A : Coefficients Ω U)
    (g : G) (ω : Ω) :=
  let η := R.P.shift g ω
  (∑ i, b.r i (R.f g ω) * A.lower (b.e i) η) + T.T (R.f g ω) (R.f g ω) (A.v η) / 3

include h

omit [FiniteDimensional ℝ U] in
theorem lower_varies (x : U) : Varies μ (fun g ω => A.lower x (R.P.shift g ω)) :=
  R.shift_varies fun l => (h.lower x).linear l

theorem unmarked_varies (x : U) : Varies μ (unmarked R A x) :=
  (lower_varies h x).add ((Varies.fixed x).triple R.first (h.vary.scalar (1/2)) T)

theorem density_varies : Varies μ (density b R A) :=
  (Varies.sum Finset.univ fun i _ =>
    (R.first.map (b.r i)).smul (lower_varies h (b.e i))).add
      ((R.first.triple R.first h.vary T).div 3)

noncomputable def K₀ (h : Equations R e X A) (x : U) : ℝ → Hilbert μ :=
  based e X (unmarked_varies h x).field

noncomputable def E (b : Coordinates T ι) (h : Equations R e X A) : G → Hilbert μ :=
  (density_varies b h).field

end QINilpotent.PaperI.Loops

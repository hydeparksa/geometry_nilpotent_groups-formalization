module

public import QINilpotent.PaperI.LoopSecond.Replacement

/-! Above the length exponent the same marked equation has a high estimate with a strict pair sum. -/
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

variable {σ : DyadicLaw G} {a d u : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) (x : U)
variable {c : Coordinates T ι} {p : ι → ℝ} (m : Measured σ R c p)
    (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (ha : 0 < a)

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)

include I h x m hf hu ha law
theorem second_above (hd : a < d)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j < d) :
    High (Square μ) ρ
      (Estimates.D law X (observe ν σ e d (R.second x)) -
        observe ν σ e (d-a) (R.first.map ((T.T x).flip A.i))) := by
  obtain ⟨b,hb,hb',hs⟩ := pair_margin x hd pair
  rw [second_observation I h x ν law,add_sub_cancel_right]
  exact unmarked_high I h x ν ρ law m hf hu ha hb hb' hs

end QINilpotent.PaperI.Loops

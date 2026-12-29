module

public import QINilpotent.PaperI.LoopSecond.Observation
public import QINilpotent.PaperI.AreaOscillation.Power

/-! Pure squares on a second increment need only the fresh power of its marked row. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable {σ : DyadicLaw G} {a d u : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) (x : U)
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)
variable {v q w : ℝ} {ι : Type*} [Fintype ι] {c : Coordinates T ι}
    {p : ι → ℝ} (m : Measured σ R c p) (hf : Boxes μ σ u R.f) (hu : 0 ≤ u)
    (ha : 0 < a) (hv : a < v) (hd : v < d)
    (pair : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ v)

include m hf hu ha hv pair I

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] in
theorem unmarked_line : LineCost e X (v-a) (sample σ (unmarked_varies h x).field) :=
  (unmarked_incoming h I m x pair).line I (unmarked_varies h x).continuous
    (unmarked_box h hf hu x) ha hv

include hd law in
theorem unmarked_high :
    High (Square μ) ρ (observe ν σ e (d-a) (unmarked_varies h x)) :=
  ((unmarked_line I h x m hf hu ha hv pair).strict ν law
    (sample_cont σ (unmarked_varies h x).continuous) (sub_lt_sub_right hd a) ρ).high

include h hd law in
theorem second_square
    (ray : RayPower e (fun g t => size t (R.row ((T.T x).flip A.i) g)) X w)
    (hw : a*w < d-a) :
    High (Square μ) ρ (Estimates.D law X (Estimates.D law X
      (observe ν σ e d (R.second x)))) := by
  rw [second_observation I h x ν law,map_add]
  have hw' := (unmarked_line I h x m hf hu ha hv pair).strict ν law
    (sample_cont σ (unmarked_varies h x).continuous) (sub_lt_sub_right hd a) ρ
  exact (hw'.derivative law (squareCosts μ) X).high.add (squareCosts μ)
    (ray_derivative ν ρ law I (R.regular _) (R.row_add _) ray hw)

end QINilpotent.PaperI.Loops

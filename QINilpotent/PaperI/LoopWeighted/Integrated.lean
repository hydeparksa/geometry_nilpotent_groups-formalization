module

public import QINilpotent.PaperI.LoopWeighted.Incoming
public import QINilpotent.PaperI.LoopUnmarked.Theorem

/-! On spatial letters the unmarked second increments may themselves be estimated by their first-coordinate pair sums. -/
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
variable {σ : DyadicLaw G} {a d u : ℝ} {p q : ι → ℝ} {c : Coordinates T ι}
    {B : Set G}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (h : Equations R e X A) (I : Letter e σ S X a) (m : Measured σ R c p)

variable [IsTopologicalGroup G] (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (ha : 0 < a)
    (hd : ∀ i j k, T.T (c.e i) (c.e j) (c.e k) ≠ 0 → p i + p j + p k ≤ d)
    (hs : ∀ i, p i + a < d)
include hf hu ha m I hd hs

theorem spatial_incoming :
    IncomingCost e σ S X a d (E c h) := by
  refine incoming_cost h I m hd (q := fun i => (d - p i)/a) ?_ ?_
  · intro i
    exact unmarked_cost h I m _ (fun j k h => by linarith [hd i j k h])
      hf hu ha (by linarith [hs i])
  intro i
  rw [mul_div_cancel₀ _ ha.ne',add_sub_cancel]

theorem spatial_line (he : a < d) :
    LineCost e X (d-a) (sample σ (E c h)) :=
  (spatial_incoming h I m hf hu ha hd hs).line I (density_varies c h).continuous
    (density_box h hf hu c) ha he

end QINilpotent.PaperI.Loops

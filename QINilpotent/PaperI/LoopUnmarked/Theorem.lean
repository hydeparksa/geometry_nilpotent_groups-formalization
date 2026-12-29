module

public import QINilpotent.PaperI.LoopUnmarked.Increment
public import QINilpotent.PaperI.LoopWeighted.Initial

/-! The unmarked second integral costs the larger of the length and the paired first powers, with an arbitrarily small loss at equality. -/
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

variable [IsTopologicalGroup G] (x : U)
    (hd : ∀ i j, T.T x (c.e i) (c.e j) ≠ 0 → p i + p j ≤ d)
include m hd I

theorem unmarked_incoming : IncomingCost e σ S X a d (unmarked_varies h x).field := by
  intro B hB
  have hc := (m.incoming hB).pair (m.fresh I B) (T.T x)
    (fun _ hz y => T.middle_zero hz _ _) (fun _ hz z => T.mem_common.mp hz _ _) hd
  refine (hc.div 2).cost ?_
  intro n z _
  let g := σ.act (n:ℤ) z.1
  let y := e.exp (((2^n:ℝ)^a*z.2) • X)
  rw [unmarked_increment h]
  refine ((lowerEndpoint_varies R x g).ae (g*y)).trans ?_
  filter_upwards [R.add g y] with ω hb
  rw [lowerEndpoint,hb,add_sub_cancel_left]
  rfl

theorem unmarked_cost (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (ha : 0 < a) (he : a < d) :
    ArmCost (d/a) (K₀ h x) :=
  (unmarked_incoming h I m x hd).growth I (unmarked_varies h x).continuous
    (unmarked_box h hf hu x) ha he

end QINilpotent.PaperI.Loops

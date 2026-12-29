module

public import QINilpotent.PaperI.TracePairs.Integral

/-! The product criterion gives the incoming bound for the unmarked part of every second increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (I : Letter e σ S Z a) (h : Equations R e Z A)

variable [IsTopologicalGroup G]
include I

theorem pair_incoming (p : T.T x ∈ products σ R d) :
    IncomingCost e σ S Z a d (unmarked_varies h x).field := by
  intro K hK
  have hc := (Sample.incoming hK).pair (Sample.fresh I K) p
  refine (hc.div 2).cost ?_
  intro n z _
  let g := σ.act (n:ℤ) z.1
  let y := e.exp (((2^n:ℝ)^a*z.2) • Z)
  rw [unmarked_increment h]
  refine ((lowerEndpoint_varies R x g).ae (g*y)).trans ?_
  filter_upwards [R.add g y] with ω hb
  rw [lowerEndpoint,hb,add_sub_cancel_left]
  rfl

variable (hf : Boxes μ σ u R.f) (hu : 0 ≤ u) (ha : 0 < a)
    (p : T.T x ∈ products σ R v) (hv : a < v)

include hf hu ha p hv

theorem pair_arm : ArmCost (v/a) (K₀ h x) :=
  (pair_incoming I h p).growth I (unmarked_varies h x).continuous
    (unmarked_box h hf hu x) ha hv

theorem pair_line : LineCost e Z (v-a) (sample σ (unmarked_varies h x).field) :=
  (pair_incoming I h p).line I (unmarked_varies h x).continuous
    (unmarked_box h hf hu x) ha hv

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)

include h law
theorem pair_square (hd : v < d)
    (ray : RayPower e (fun g t => size t (R.row ((T.T x).flip A.i) g)) Z s)
    (hs : a*s < d-a) :
    High (Square μ) ρ (Estimates.D law Z (Estimates.D law Z
      (observe ν σ e d (R.second x)))) := by
  rw [second_observation I h x ν law,map_add]
  have hw := (pair_line I h hf hu ha p hv).strict ν law
    (sample_cont σ (unmarked_varies h x).continuous) (sub_lt_sub_right hd a) ρ
  exact (hw.derivative law (squareCosts μ) Z).high.add (squareCosts μ)
    (ray_derivative ν ρ law I (R.regular _) (R.row_add _) ray hs)

end QINilpotent.PaperI.Traces

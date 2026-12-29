module

public import QINilpotent.PaperI.TraceFirst.Scales

/-! The first and the ordered readings require different projections. Only a fresh mixed bound enters the ordered reading. -/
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
namespace First

variable {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    {r h m : ℝ} (z : Scales a r h m)

structure Counts (σ : DyadicLaw G) (R : Powers.Potential S T) (f : Flag.Frame T ι)
    (B : Submodule ℝ U) (a m : ℝ) : Prop where
  full : Boxes μ σ 1 R.f
  measured : Loops.Measured σ R (Coordinates.frame f) (fee f 1)
  regular : OnBox σ R (radical T).dualAnnihilator (1/2)
  mixed : OnBox σ R (Traces.mixed T B) a
  second : OnBox σ R (Traces.second T B) m
  third : OnBox σ R (Traces.third T B) m

variable (q : Counts σ R f B a m) (le : radical T ≤ B) (hx : x ∈ B)
include q

theorem outer : OnBox σ R (Traces.outer T B) m := (q.third.sup q.second).sub outer_le

include z le hx
variable [FiniteDimensional ℝ U]

theorem unmarked : T.T x ∈ products σ R (2*a) :=
  spatial_pairs le hx q.regular q.mixed q.second z.low.le (z.low.le.trans z.order)
    (by linarith) (by linarith [z.pair])

theorem ordered_spatial (I : Letter e σ S Z 1)
    (fresh : OnArm e R Z 1 (Traces.mixed T B) h) :
    ordered T x ∈ integrals e σ R Z 1 (1+(a+r)-1) := by
  have hm := z.positive.le.trans z.order
  have ho := outer q
  refine one_sided le hx
    ((ho.sup (q.regular.raise (z.low.le.trans z.order))).integral fresh hm ?_)
    (q.regular.integral (q.third.arm I zero_lt_one hm) (by norm_num) ?_)
  · linarith [z.cap,z.cheap,z.gap]
  linarith [z.pair,z.gap]

end First

end QINilpotent.PaperI.Traces

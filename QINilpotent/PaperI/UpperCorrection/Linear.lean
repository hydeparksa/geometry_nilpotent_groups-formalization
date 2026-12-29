module

public import QINilpotent.PaperI.UpperCorrection.Base

/-! The correction is itself an additive cocycle. Its increment is independent of the right-hand interval. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ]
variable (D : Slopes R A e Y s β)
include D

omit D in
noncomputable def adjustment (R : Potential S T) (A : Diagonal T ι)
    (β : ι → Hilbert μ) (g : G) : Hilbert μ :=
  ∑ j, product (β j) (R.row (A.x j) g)

theorem Slopes.regular : Areas.Regular (adjustment R A β) :=
  Areas.Regular.sum Finset.univ fun j _ =>
    (Areas.Regular.fixed (D.poly j).all).product (R.regular _)

omit [IsProbabilityMeasure μ]

theorem Slopes.additive : Scaling.Additive S (adjustment R A β) := by
  intro g y
  rw [adjustment,adjustment,adjustment,_root_.map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (D.poly j).all
  have t := R.regular (A.x j)
  rw [R.row_add,product_add h (t.all _) (R.P.all _ (t.all _)),
    spatial_product R.P h (t.all _),D.fixed]

theorem Slopes.box {σ : DyadicLaw G} {b : ℝ}
    (m : Measured σ R A.coordinates (fun _ => b)) :
    BoxCost b (sample σ (adjustment R A β)) := by
  intro K hK
  refine CostOn.sum Finset.univ (fun j _ => ?_)
  have u := (CostOn.fixed (D.poly j) K).product (m (.inl j) K hK)
  rw [zero_add] at u
  exact u

end QINilpotent.PaperI.Upper

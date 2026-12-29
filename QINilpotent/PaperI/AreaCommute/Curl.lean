module

public import QINilpotent.PaperI.AreaCommute.Wedge
public import QINilpotent.PaperI.MarkRows.Mean

/-! The mixed derivatives of a single potential commute against arbitrary tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Y Z : L}
    {f u v x y z u' v' : G → Hilbert μ} {φ : Kernel e}

variable [IsProbabilityMeasure μ]

theorem ones_product {a : Hilbert μ} (ha : All a) : product (ones μ) a = a := by
  have hc : All (ones μ) := (HasMoments.const _).congr (Lp.coeFn_const 2 μ (1:ℝ)).symm
  apply Lp.ext
  filter_upwards [product_ae hc ha,Lp.coeFn_const 2 μ (1:ℝ)] with ω he ho
  rw [he,ones,ho,Function.const_apply,one_mul]

omit [IsProbabilityMeasure μ] in
theorem zero_product {a : Hilbert μ} (ha : All a) : product 0 a = 0 := by
  rw [product_comm,product_zero ha]

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]

variable [FiniteDimensional ℝ L] [ν.IsMulRightInvariant] [SFinite ν] (law : smoothLaw e)

include law in
theorem Crosses.curl (hv : Regular v) (hy : Regular y) (hz : Regular z)
    (dv : DAlong e Y v y) (dv' : DAlong e Z v z)
    (hc : Crosses e Y Z v) (φ : Kernel e) :
    pair ν _ hy.continuous (testField law univ Z φ) =
      pair ν _ hz.continuous (testField law univ Y φ) := by
  have hh : All (ones μ) := (HasMoments.const _).congr (Lp.coeFn_const 2 μ (1:ℝ)).symm
  have du (X : L) : DAlong e X (fun _ => ones μ) (fun _ => 0) := fun _ => hasDerivAt_const _ _
  have ht := hc.wedge ν law (Regular.fixed hh) hv (Regular.fixed Bound.zero.all)
    (Regular.fixed Bound.zero.all) hy hz (du Y) (du Z) dv dv' φ
  apply sub_eq_zero.mp
  simpa only [pair_apply,ones_product (hy.all _),ones_product (hz.all _),
    zero_product (hy.all _),zero_product (hz.all _),sub_self] using ht

end QINilpotent.PaperI.Areas

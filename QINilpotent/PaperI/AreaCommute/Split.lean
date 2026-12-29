module

public import QINilpotent.PaperI.AreaCommute.Curl

/-! Splitting off the horizontal axis leaves only the vertical increment in the critical area identity. -/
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


variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ L]

variable [ν.IsMulRightInvariant] [SFinite ν] (law : smoothLaw e)

include law in
theorem Crosses.horizontal (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (hy : Regular y) (hz : Regular z) (hf : Regular f)
    (du : DAlong e Y u x) (u₀ : DAlong e Z u (fun _ => 0))
    (x₀ : DAlong e Z x (fun _ => 0)) (df : DAlong e Z f z)
    (dv : DAlong e Y v y) (dv' : DAlong e Z v z)
    (hc : Crosses e Y Z v) (φ : Kernel e) :
    pair ν _ (hu.product hy).continuous (testField law univ Z φ) -
      pair ν _ (hu.product hz).continuous (testField law univ Y φ) =
    - pair ν _ (hf.product hx).continuous (testField law univ Z φ) := by
  have ht := hc.wedge ν law hu hv hx (Regular.fixed Bound.zero.all)
    hy hz du u₀ dv dv' φ
  rw [ht]
  have hm := by_parts law ν (hf.product hx).continuous
    ((hz.product hx).add (hf.product (Regular.fixed Bound.zero.all))).continuous
    Z (df.sum_product hf hx hz (Regular.fixed Bound.zero.all) x₀) φ
  rw [← hm]
  simp only [pair_apply,zero_product (hy.all _),product_zero (hf.all _),
    smul_zero,integral_zero,sub_zero,add_zero,product_comm (x _) (z _)]

end QINilpotent.PaperI.Areas

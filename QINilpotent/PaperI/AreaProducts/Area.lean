module

public import QINilpotent.PaperI.AreaProducts.Split

/-! Based integrals of one or two fresh increments against a stationary velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Flow
variable (U : Flow μ) {x y z : Hilbert μ}

noncomputable def density (x y : Hilbert μ) (t : ℝ) :=
  product (U.primitive t x) (U.T t y)

noncomputable def area (x y : Hilbert μ) := total (U.density x y)

noncomputable def triple (x y z : Hilbert μ) (t : ℝ) :=
  product (U.primitive t x) (U.density y z t)

noncomputable def cubic (x y z : Hilbert μ) := total (U.triple x y z)

variable [IsProbabilityMeasure μ]

theorem density_regular (hx : All x) (hy : All y) : Regular (U.density x y) :=
  (U.regular hx).product (U.orbit hy)

theorem triple_regular (hx : All x) (hy : All y) (hz : All z) : Regular (U.triple x y z) :=
  (U.regular hx).product (U.density_regular hy hz)

theorem area_regular (hx : All x) (hy : All y) : Regular (U.area x y) :=
  (U.density_regular hx hy).total

theorem cubic_regular (hx : All x) (hy : All y) (hz : All z) : Regular (U.cubic x y z) :=
  (U.triple_regular hx hy hz).total

theorem density_split (hx : All x) (hy : All y) (s t : ℝ) :
    U.density x y (s+t) = U.T s (U.density x y t) +
      product (U.primitive s x) (U.T s (U.T t y)) := by
  have ha := U.regular hx
  have hb := U.orbit hy
  rw [density,density,U.cocycle,U.add,
    U.map_product s (ha.all t) (hb.all t),
    add_product (ha.all s) ((ha.shift U s).all t) ((hb.shift U s).all t),add_comm]

theorem area_defect (hx : All x) (hy : All y) (s t : ℝ) :
    U.defect (U.area x y) s t = product (U.primitive s x) (U.T s (U.primitive t y)) := by
  have hx' := (U.regular hx).all s
  have hy' := (U.orbit hy).shift U s
  rw [area,(U.density_regular hx hy).split ((Regular.fixed hx').product hy') U s t
    (U.density_split hx hy s), hy'.total_product, (U.orbit hy).total_shift]
  rfl

end Flow

end QINilpotent.PaperI.Areas

module

public import QINilpotent.PaperI.AreaProducts.Area

/-! A split of the cubic integral leaves two based areas and a product of three increments. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem expand {a b c d e : Hilbert μ} (ha : All a) (hb : All b) (hc : All c)
    (hd : All d) (he : All e) :
    product (a+b) (c+product d e) = product b c +
      (product a c + (product d (product b e) + product (product a d) e)) := by
  rw [add_product ha hb (hc.add (product_all hd he)),
    product_add ha hc (product_all hd he),product_add hb hc (product_all hd he),
    product_left_comm hb hd he,product_assoc ha hd he]
  abel

namespace Flow
variable (U : Flow μ) {x y z : Hilbert μ}

variable [IsProbabilityMeasure μ]

theorem triple_split (hx : All x) (hy : All y) (hz : All z) (s t : ℝ) :
    U.triple x y z (s+t) = U.T s (U.triple x y z t) +
      (product (U.primitive s x) (U.T s (U.density y z t)) +
       (product (U.primitive s y) (U.T s (U.density x z t)) +
        product (product (U.primitive s x) (U.primitive s y)) (U.T s (U.T t z)))) := by
  have ha := U.regular hx
  have hb := U.regular hy
  have hc := U.orbit hz
  have hd := U.density_regular hy hz
  rw [triple,triple,U.cocycle,U.density_split hy hz,U.map_product s (ha.all t) (hd.all t),
    show U.density x z t = product (U.primitive t x) (U.T t z) from rfl, U.map_product s (ha.all t) (hc.all t)]
  exact expand (ha.all s) ((ha.shift U s).all t) ((hd.shift U s).all t)
    (hb.all s) ((hc.shift U s).all t)

theorem cubic_defect (hx : All x) (hy : All y) (hz : All z) (s t : ℝ) :
    U.defect (U.cubic x y z) s t =
      product (U.primitive s x) (U.T s (U.area y z t)) +
      (product (U.primitive s y) (U.T s (U.area x z t)) +
       product (product (U.primitive s x) (U.primitive s y)) (U.T s (U.primitive t z))) := by
  have h1 := (U.regular hx).all s
  have h2 := (U.regular hy).all s
  have ha := (U.density_regular hy hz).shift U s
  have hb := (U.density_regular hx hz).shift U s
  have hc := (U.orbit hz).shift U s
  have a := (Regular.fixed h1).product ha
  have b := (Regular.fixed h2).product hb
  have c := (Regular.fixed (product_all h1 h2)).product hc
  rw [cubic,(U.triple_regular hx hy hz).split (a.add (b.add c)) U s t
    (U.triple_split hx hy hz s),a.total_add (b.add c),b.total_add c,
    ha.total_product,hb.total_product,hc.total_product,
    (U.density_regular hy hz).total_shift,(U.density_regular hx hz).total_shift,
    (U.orbit hz).total_shift]
  rfl

end Flow

end QINilpotent.PaperI.Areas

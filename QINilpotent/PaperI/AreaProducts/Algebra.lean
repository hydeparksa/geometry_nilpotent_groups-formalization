module

public import QINilpotent.PaperI.AreaProducts.Product

/-! The algebra of pointwise products and stationary translations. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y z : Hilbert μ} {K J : ℝ≥0∞ → ℝ}

theorem product_comm (x y : Hilbert μ) : product x y = product y x := times_comm _ _

theorem product_assoc (hx : All x) (hy : All y) (hz : All z) :
    product (product x y) z = product x (product y z) := by
  apply Lp.ext
  filter_upwards [product_ae (product_all hx hy) hz,product_ae hx (product_all hy hz),
    product_ae hx hy,product_ae hy hz] with ω hl hr hxy hyz
  rw [hl,hr,hxy,hyz,mul_assoc]

theorem product_left_comm (hx : All x) (hy : All y) (hz : All z) :
    product x (product y z) = product y (product x z) := by
  rw [← product_assoc hx hy hz, product_comm x y,product_assoc hy hx hz]

theorem product_add (hx : All x) (hy : All y) (hz : All z) :
    product x (y+z) = product x y + product x z := by
  apply Lp.ext
  filter_upwards [product_ae hx (hy.add hz),Lp.coeFn_add y z,
    Lp.coeFn_add (product x y) (product x z),product_ae hx hy,product_ae hx hz]
    with ω hl ha hr hxy hxz
  simp only [hl,ha,hr,Pi.add_apply,hxy,hxz,mul_add]

theorem add_product (hx : All x) (hy : All y) (hz : All z) :
    product (x+y) z = product x z + product y z := by
  rw [product_comm,product_add hz hx hy,product_comm z x,product_comm z y]

theorem product_sub (hx : All x) (hy : All y) (hz : All z) :
    product x (y-z) = product x y - product x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← product_add hx (hy.sub hz) hz,sub_add_cancel]

theorem product_smul (hx : All x) (hy : All y) (c : ℝ) :
    product x (c • y) = c • product x y := by
  apply Lp.ext
  filter_upwards [product_ae hx (hy.smul c),Lp.coeFn_smul c y,
    Lp.coeFn_smul c (product x y),product_ae hx hy] with ω hl ha hr hxy
  simp only [hl,ha,hr,Pi.smul_apply,hxy,smul_eq_mul,mul_left_comm]

theorem spatial_product {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (P : Spatial S) (hx : All x) (hy : All y) (g : G) :
    S.T g (product x y) = product (S.T g x) (S.T g y) := by
  apply Lp.ext
  apply ((P.apply g _).trans ((P.mp g).quasiMeasurePreserving.ae_eq_comp
    (product_ae hx hy))).trans
  exact ((product_ae (P.all g hx) (P.all g hy)).trans ((P.apply g x).mul (P.apply g y))).symm

theorem Flow.map_product (U : Flow μ) (t : ℝ) (hx : All x) (hy : All y) :
    U.T t (product x y) = product (U.T t x) (U.T t y) :=
  spatial_product U.P hx hy _

end QINilpotent.PaperI.Areas

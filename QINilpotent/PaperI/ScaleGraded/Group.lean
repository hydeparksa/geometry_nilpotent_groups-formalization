module

public import QINilpotent.PaperI.ScaleLayers.Triangular
public import QINilpotent.PaperII.Carnot.Stratification

/-! The fibre at zero, with its own group law and exponential chart. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

structure Point (P : Split C) where
  log : L

instance : TopologicalSpace P.Point := TopologicalSpace.induced Point.log inferInstance

def coord : L ≃ₜ P.Point where
  toFun := Point.mk
  invFun := Point.log
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

theorem poly_zero : PolynomialMap (fun p : L × L => P.prod 0 p.1 p.2) :=
  P.poly_prod (.const 0) (.linear (LinearMap.fst ℝ L L)) (.linear (LinearMap.snd ℝ L L))

noncomputable instance : Group P.Point where
  one := ⟨0⟩
  mul x y := ⟨P.prod 0 x.log y.log⟩
  inv x := ⟨-x.log⟩
  mul_assoc x y z := congrArg Point.mk (P.assoc 0 x.log y.log z.log)
  one_mul x := congrArg Point.mk (P.prod_left 0 x.log)
  mul_one x := congrArg Point.mk (P.prod_right 0 x.log)
  inv_mul_cancel x := congrArg Point.mk (P.prod_neg 0 x.log)

instance : IsTopologicalGroup P.Point where
  continuous_mul := P.coord.continuous.comp (P.poly_zero.continuous.comp
    ((P.coord.symm.continuous.comp continuous_fst).prodMk
      (P.coord.symm.continuous.comp continuous_snd)))
  continuous_inv := P.coord.continuous.comp (P.coord.symm.continuous.neg)

noncomputable def chart : ExpChart P.Point L where
  exp := P.coord
  zero := rfl
  line x a b := congrArg Point.mk (P.line 0 x a b).symm
  smooth := P.poly_zero.smooth.differentiable (by simp) _

theorem smooth : ContDiff ℝ ∞ P.chart.product := P.poly_zero.smooth

theorem chart_prod (x y : L) : P.chart.product (x,y) = P.prod 0 x y := rfl

theorem chart_mul (x y : L) : P.chart.exp x * P.chart.exp y = P.chart.exp (P.prod 0 x y) :=
  rfl

end Split

end QINilpotent.PaperI.Scaling

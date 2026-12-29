module

public import QINilpotent.PaperI.ScaleLayers.Differential

/-! Inverse differential and the logarithmic equation for one segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : U → L} {t : U → ℝ}

noncomputable def velocity (t : ℝ) (x y : L) :=
  ∑ j ∈ Finset.range c, (fun v => v - P.diff t x v)^[j] y

theorem poly_velocity (ht : PolynomialMap t) (hx : PolynomialMap x) (hy : PolynomialMap y) :
    PolynomialMap (fun u => P.velocity (t u) (x u) (y u)) :=
  PolynomialMap.sum _ fun j _ =>
    poly_iter (f := fun u v => v - P.diff (t u) (x u) v)
      (fun h => h.sub (P.poly_diff ht hx h)) hy j

theorem velocity_scale (t : ℝ) (x y : L) :
    P.velocity t (P.dil t x) (P.dil t y) = P.dil t (e.psi x y) := by
  rw [velocity,C.psi_series,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply P.iter_scale
  intro z
  rw [P.diff_scale]
  exact (map_sub (P.dil t) z (e.dexp x z)).symm

theorem product_der (C : CentralFiltration e c) (x y : L) (s : ℝ) :
    HasDerivAt (fun r : ℝ => e.product (x,r • y)) (e.psi (e.product (x,s • y)) y) s := by
  have cd : ContDiff ℝ ∞ (fun r : ℝ => e.product (x,r • y)) :=
    C.smooth.comp (contDiff_const.prodMk (contDiff_id.smul contDiff_const))
  have b := ExpChart.dexp_product C.smooth x y s
  exact (cd.differentiable (by simp) _).hasDerivAt.congr_deriv
    ((ExpChart.psi_dexp C.smooth _ _).symm.trans (congrArg (e.psi _) b))

end Split

end QINilpotent.PaperI.Scaling

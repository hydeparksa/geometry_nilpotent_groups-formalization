module

public import QINilpotent.PaperI.ScaleLayers.Bracket

/-! The finite series for the logarithmic differential in scaled coordinates. -/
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

theorem poly_iter {f : U → L → L}
    (h : ∀ {g : U → L}, PolynomialMap g → PolynomialMap (fun u => f u (g u)))
    (hy : PolynomialMap y) (j : ℕ) : PolynomialMap (fun u => (f u)^[j] (y u)) := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact h ih

theorem iter_scale {t : ℝ} {F : L → L} {A : L →L[ℝ] L}
    (h : ∀ z, F (P.dil t z) = P.dil t (A z)) (y : L) (j : ℕ) :
    F^[j] (P.dil t y) = P.dil t ((A^j) y) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,h,pow_succ']; rfl

noncomputable def diff (t : ℝ) (x y : L) :=
  ∑ j ∈ Finset.range c, ((j+1).factorial : ℝ)⁻¹ • (P.br t (-x))^[j] y

theorem poly_diff (ht : PolynomialMap t) (hx : PolynomialMap x) (hy : PolynomialMap y) :
    PolynomialMap (fun u => P.diff (t u) (x u) (y u)) :=
  PolynomialMap.sum _ fun j _ => (PolynomialMap.const _).smul
    (poly_iter (f := fun u => P.br (t u) (-x u)) (fun h => P.poly_br ht hx.neg h) hy j)

theorem diff_scale (t : ℝ) (x y : L) :
    P.diff t (P.dil t x) (P.dil t y) = P.dil t (e.dexp x y) := by
  rw [diff,← map_neg,C.dexp_series,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.iter_scale (A := e.ad (-x)) (P.br_scale t (-x)),map_smul]

end Split

end QINilpotent.PaperI.Scaling

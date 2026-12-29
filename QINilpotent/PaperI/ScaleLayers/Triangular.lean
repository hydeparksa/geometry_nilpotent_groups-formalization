module

public import QINilpotent.PaperI.ScaleLayers.Associative

/-! Triangularity of the correction term, including at the graded fibre. -/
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
variable [FiniteDimensional ℝ L]

noncomputable def cross (i : ℕ) (t : ℝ) (x y : L) := P.pr i (P.prod t x y - (x+y))

theorem poly_cross {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : U → L} {t : U → ℝ}
    (i : ℕ) (ht : PolynomialMap t) (hx : PolynomialMap x) (hy : PolynomialMap y) :
    PolynomialMap (fun u => P.cross i (t u) (x u) (y u)) :=
  ((P.poly_prod ht hx hy).sub (hx.add hy)).map (P.pr i)

theorem cross_inv (i : ℕ) {t : ℝ} (ht : t ≠ 0) (x y : L) : P.cross i t x y =
    P.pr i (P.dil t (e.product (P.dil t⁻¹ x,P.dil t⁻¹ y) - (P.dil t⁻¹ x + P.dil t⁻¹ y))) := by
  rw [cross,P.prod_inv ht,map_sub (P.dil t),map_add,P.cancel ht,P.cancel ht]

theorem cross_agree {i : ℕ} (t : ℝ) {a b x y : L} (h : a-b ∈ series C i)
    (k : x-y ∈ series C i) : P.cross i t a x = P.cross i t b y := by
  refine fill (P.poly_cross i PolynomialMap.identity (.const a) (.const x)).continuous
    (P.poly_cross i PolynomialMap.identity (.const b) (.const y)).continuous (fun r hr => ?_) t
  have ha := P.dil_mem r⁻¹ h
  have hx := P.dil_mem r⁻¹ k
  rw [map_sub] at ha hx
  have m := (intrinsic C).product_error ha hx
  rw [P.cross_inv i hr,P.cross_inv i hr,← sub_eq_zero,← map_sub,← map_sub]
  exact P.kill (Nat.lt_succ_self i) (P.dil_mem r m)

theorem diagonal (i : ℕ) (t : ℝ) (x : L) : P.cross i t x x = 0 := by
  rw [cross,double,sub_self,map_zero]

theorem triangular (i : ℕ) (t : ℝ) (x y : L) :
    P.pr i (P.prod t x y) = P.pr i x + P.pr i y + P.cross i t (P.head i x) (P.head i y) := by
  rw [← P.cross_agree t (P.above i x) (P.above i y),cross,map_sub,map_add]
  abel

theorem first (t : ℝ) (x y : L) :
    P.pr 0 (P.prod t x y) = P.pr 0 x + P.pr 0 y := by
  rw [P.triangular,← P.sum_lt,← P.sum_lt,Finset.range_zero,Finset.sum_empty,Finset.sum_empty,
    P.diagonal,add_zero]

end Split

end QINilpotent.PaperI.Scaling

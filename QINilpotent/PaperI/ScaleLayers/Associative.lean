module

public import QINilpotent.PaperI.ScaleLayers.Units

/-! Associativity and the compatibility between dilations and the family of products. -/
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

theorem assoc (t : ℝ) (x y z : L) :
    P.prod t (P.prod t x y) z = P.prod t x (P.prod t y z) := by
  have p {f g : ℝ → L} (hf : PolynomialMap f) (hg : PolynomialMap g) :=
    P.poly_prod PolynomialMap.identity hf hg
  refine fill (p (p (.const x) (.const y)) (.const z)).continuous
    (p (.const x) (p (.const y) (.const z))).continuous (fun r hr => ?_) t
  simp only [P.prod_inv hr,P.inv_cancel hr,ExpChart.product,e.exp.apply_symm_apply,mul_assoc]

theorem natural (s t : ℝ) (x y : L) :
    P.dil s (P.prod t x y) = P.prod (s*t) (P.dil s x) (P.dil s y) := by
  by_cases hs : s = 0
  · simp [hs]
  refine fill (((P.dil s).continuous_of_finiteDimensional).comp (P.cont_prod x y))
    ((P.cont_prod _ _).comp (continuous_const.mul continuous_id)) (fun r hr => ?_) t
  change P.dil s (P.prod r x y) = P.prod (s*r) (P.dil s x) (P.dil s y)
  rw [P.prod_inv hr,P.dil_dil,P.prod_inv (mul_ne_zero hs hr),P.dil_dil,P.dil_dil,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ hs,mul_one]

theorem graded (s : ℝ) (x y : L) :
    P.dil s (P.prod 0 x y) = P.prod 0 (P.dil s x) (P.dil s y) := by
  rw [P.natural,mul_zero]

end Split

end QINilpotent.PaperI.Scaling

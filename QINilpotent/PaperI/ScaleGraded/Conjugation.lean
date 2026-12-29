module

public import QINilpotent.PaperI.ScaleGraded.Group

/-! Specialising the adjoint derivative to the graded fibre. -/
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

noncomputable def conj (x y : L) (t s : ℝ) : L :=
  P.prod t (P.prod t (s • x) y) (-(s • x))

theorem cont_der (x y : L) : Continuous (fun t => deriv (P.conj x y t) 0) := by
  have t := PolynomialMap.linear (LinearMap.fst ℝ ℝ ℝ)
  have a := (PolynomialMap.linear (LinearMap.snd ℝ ℝ ℝ)).smul (.const x)
  have cd : ContDiff ℝ ∞ (Function.uncurry (P.conj x y)) :=
    (P.poly_prod t (P.poly_prod t a (.const y)) a.neg).smooth
  exact ((cd.fderiv (g := fun _ => 0) contDiff_const (n := ∞) (by simp)).clm_apply
    (contDiff_const (c := (1 : ℝ)))).continuous

theorem conj_inv {t : ℝ} (ht : t ≠ 0) (x y : L) (s : ℝ) :
    P.conj x y t s = P.dil t (e.Ad (e.exp (s • P.dil t⁻¹ x)) (P.dil t⁻¹ y)) := by
  rw [conj,P.prod_inv ht,P.prod_inv ht,P.inv_cancel ht,map_neg,map_smul]
  apply congrArg (P.dil t)
  apply e.exp.injective
  simp only [ExpChart.product,e.exp.apply_symm_apply,e.neg,e.exp_Ad]

theorem conj_der {t : ℝ} (ht : t ≠ 0) (x y : L) : deriv (P.conj x y t) 0 = P.br t x y := by
  have der := (P.dil t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (ExpChart.ad_deriv_apply C.smooth (P.dil t⁻¹ x) (P.dil t⁻¹ y))
  have eq := der.deriv
  simp only [Function.comp_def,LinearMap.coe_toContinuousLinearMap',← P.conj_inv ht,
    ← P.br_scale,P.cancel ht] at eq
  exact eq

theorem chart_ad (x y : L) : P.chart.ad x y = P.br 0 x y := by
  have h : P.conj x y 0 = fun s => P.chart.Ad (P.chart.exp (s • x)) y := by
    funext s
    apply P.chart.exp.injective
    rw [P.chart.exp_Ad,← P.chart.neg,P.chart_mul,P.chart_mul]
    rfl
  have eq := fill (P.cont_der x y)
    (P.poly_br PolynomialMap.identity (.const x) (.const y)).continuous
    (fun _ ht => P.conj_der ht x y) 0
  rwa [h,(ExpChart.ad_deriv_apply P.smooth x y).deriv] at eq

end Split

end QINilpotent.PaperI.Scaling

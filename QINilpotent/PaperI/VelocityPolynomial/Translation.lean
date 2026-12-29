module

public import QINilpotent.PaperI.OuterGraded.Inner
public import QINilpotent.Common.RelativeVelocity

/-! The differential of a left translation is polynomial in the logarithm and the direction. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

include Q

theorem psi_poly : PolynomialMap (fun x : M × M => d.psi x.1 x.2) := by
  obtain ⟨B,hB,eB⟩ := poly_slope (Cocycle.product_poly Q)
  have he (x y : M) : B (0,(x,0),(0,y)) = d.psi x y := by
    have hh := poly_slope_at_zero hB eB (x,0) (0,y)
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add] at hh
    have ht : HasDerivAt (fun t : ℝ => t • y) y 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const y
    have hd := ExpChart.left_at_zero D.smooth x
    have hv : (0:ℝ) • y = 0 := zero_smul _ _
    rw [← hv] at hd
    have hs := hd.comp_hasDerivAt 0 ht
    exact hh.unique hs
  simp_rw [← he]
  exact hB.comp ((PolynomialMap.const _).pair
    (((PolynomialMap.linear (LinearMap.fst ℝ M M)).pair (.const _)).pair
      ((PolynomialMap.const _).pair (.linear (LinearMap.snd ℝ M M)))))

theorem relative_poly : PolynomialMap (fun x : M × M => d.relative x.1 x.2) := by
  have he (x : M × M) : d.relative x.1 x.2 = d.product (-x.1,x.2) := by
    simp only [ExpChart.relative,ExpChart.product,d.neg]
  simp_rw [he]
  exact (Cocycle.product_poly Q).comp
    ((PolynomialMap.linear (LinearMap.fst ℝ M M)).neg.pair (.linear (LinearMap.snd ℝ M M)))

end QINilpotent.PaperI.Scaling

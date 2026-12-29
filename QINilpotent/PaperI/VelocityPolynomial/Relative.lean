module

public import QINilpotent.PaperI.VelocityPolynomial.Translation

/-! The velocity of a rebased pair splits into the velocity difference and a polynomial correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

noncomputable def correction (d : ExpChart H M) (p : M × M × M) :=
  d.ad p.1 p.2.1 + d.psi p.1 (p.2.2 - p.2.1) - (p.2.2 - p.2.1)

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem psi_id (law : smoothLaw d) (x : M) : d.psi 0 x = x := by
  simpa only [d.dexp_zero,ContinuousLinearMap.id_apply] using ExpChart.psi_dexp law 0 x

omit [FiniteDimensional ℝ M] in
theorem correction_zero (law : smoothLaw d) (x y : M) : correction d (0,x,y) = 0 := by
  simp [correction,psi_id law]

include Q in
theorem correction_poly : PolynomialMap (correction d) := by
  have b := PolynomialMap.linear (LinearMap.fst ℝ M (M × M))
  have p := PolynomialMap.linear (LinearMap.snd ℝ M (M × M))
  have x := p.map (LinearMap.fst ℝ M M)
  have y := p.map (LinearMap.snd ℝ M M)
  have a : PolynomialMap (fun p : M × M × M => d.ad p.1 p.2.1) :=
    b.bilinear x d.ad.toLinearMap₁₂
  exact (a.add ((psi_poly Q).comp (b.pair (y.sub x)))).sub (y.sub x)

omit [FiniteDimensional ℝ M] in
theorem relative_rate (law : smoothLaw d) (b x y : M) :
    HasDerivAt (fun t : ℝ => d.relative (0 + t • x) (b + t • d.psi b y))
      ((y-x) + correction d (b,x,y)) 0 := by
  have hx : d.leftVelocity (fun t : ℝ => d.exp (t • x)) x 0 := by
    simpa only [ExpChart.leftVelocity,zero_smul,d.zero,inv_one,one_mul,d.exp.symm_apply_apply,
      one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const x
  have hy : d.leftVelocity (fun t : ℝ => d.exp (b + t • d.psi b y)) y 0 := by
    have hh := ExpChart.dexp_line law b (d.psi b y) 1
    simpa only [ExpChart.leftVelocity,zero_smul,add_zero,one_smul,ExpChart.dexp_psi law,
      ExpChart.relative] using hh
  have he := ExpChart.relative_velocity law hx hy
  simp only [zero_smul,d.zero,inv_one,one_mul,add_zero,d.exp.symm_apply_apply] at he
  simp only [correction,add_sub_cancel,zero_add]
  exact he

end QINilpotent.PaperI.Scaling

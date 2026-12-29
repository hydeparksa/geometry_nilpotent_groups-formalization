module

public import QINilpotent.PaperI.HessianVelocity.Negative

/-! A fresh factor and the derivative of the moving horizontal correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open scoped ContDiff

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)

include D

omit [FiniteDimensional ℝ M] in
theorem fresh_velocity (s Z u : M) :
    d.leftVelocity (fun t : ℝ => d.exp s * d.exp (t • Z) * d.exp (-(s + t • u)))
      (d.Ad (d.exp s) Z - d.dexp (-s) u) 0 := by
  have v := ExpChart.dexp_deriv D.smooth
    ((((hasDerivAt_id' (0:ℝ)).smul_const u).const_add s).neg)
  simp only [Pi.neg_apply,one_smul,zero_smul,add_zero,map_neg] at v
  have a : HasDerivAt (fun t : ℝ => t • d.Ad (d.exp s) Z) (d.Ad (d.exp s) Z) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (d.Ad (d.exp s) Z)
  have z : d.relative (-s) (-(s + (0:ℝ) • u)) = 0 := by simp [d.relative_self]
  have der := d.product_deriv a v (zero_smul _ _) z
  have eq (t : ℝ) :
      d.product (t • d.Ad (d.exp s) Z, d.relative (-s) (-(s + t • u))) =
      d.exp.symm (d.exp s * d.exp (t • Z) * d.exp (-(s + t • u))) := by
    apply d.exp.injective
    simp only [ExpChart.product,← map_smul, d.exp.apply_symm_apply,d.exp_Ad,d.exp_relative,d.neg]
    group
  simp only [eq] at der
  simpa only [ExpChart.leftVelocity,zero_smul,add_zero,d.zero,mul_one,d.neg,mul_inv_cancel,
    inv_one,one_mul,sub_eq_add_neg] using! der

end QINilpotent.PaperI.Powers

module

public import QINilpotent.PaperI.HessianVelocity.Fresh

/-! The exact logarithmic step with the incoming first error held fixed. -/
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

def step (d : ExpChart H M) (K s Y Z u : M) : M :=
  d.exp.symm ((d.exp Y)⁻¹ * (d.exp K * (d.exp s * d.exp Z * d.exp (-(s+u)))))

noncomputable def tangent (d : ExpChart H M) (K s Y Z u : M) : M :=
  d.ad K Y + d.psi K (d.Ad (d.exp s) Z - d.dexp (-s) u - Y)

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem step_zero (K s : M) : step d K s 0 0 0 = K := by
  simp [step,d.zero,d.neg]

omit [FiniteDimensional ℝ M] in
include D in
theorem step_deriv (K s Y Z u : M) :
    HasDerivAt (fun t : ℝ => step d K s (t • Y) (t • Z) (t • u))
      (tangent d K s Y Z u) 0 := by
  have ref : d.leftVelocity (fun t : ℝ => d.exp (t • Y)) Y 0 := by
    simpa only [ExpChart.leftVelocity,zero_smul,d.zero,inv_one,one_mul,d.exp.symm_apply_apply,
      one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const Y
  have der := ExpChart.relative_velocity D.smooth ref
    ((fresh_velocity D s Z u).translate (d.exp K))
  simp only [zero_smul,d.zero,add_zero,d.neg,inv_one,one_mul,mul_one,mul_inv_cancel,
    d.exp.symm_apply_apply] at der
  simpa only [step,d.neg] using! der

end QINilpotent.PaperI.Powers

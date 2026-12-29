module

public import QINilpotent.PaperI.ExampleWaves.Strip

/-! The three entries of the Hessian on the strip. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal


noncomputable def xx (p : Plane) := -A p.2 * cos p.1 - 4 * B p.2 * sin (2*p.1)
noncomputable def xy (p : Plane) := -deriv A p.2 * sin p.1 + 2 * deriv B p.2 * cos (2*p.1)
noncomputable def yy (p : Plane) := deriv (deriv A) p.2 * cos p.1 +
  deriv (deriv B) p.2 * sin (2*p.1)

theorem dU (p v : Plane) : fderiv ℝ U p v = xx p * v.1 + xy p * v.2 := by
  have h := x_derivative p v
  have k := y_derivative p v
  have a := (smoothA.differentiable (by simp) _).hasDerivAt.comp 0 k
  have b := (smoothB.differentiable (by simp) _).hasDerivAt.comp 0 k
  have d := (line_derivative first.smooth p v).unique
    ((a.neg.mul h.sin).add ((b.const_mul 2).mul (h.const_mul 2).cos))
  simp only [Function.comp_apply,Pi.neg_apply,zero_smul,add_zero] at d
  rw [d]
  unfold xx xy
  ring

theorem dW (p v : Plane) : fderiv ℝ W p v = xy p * v.1 + yy p * v.2 := by
  have h := x_derivative p v
  have k := y_derivative p v
  have a := (smoothA'.differentiable (by simp) _).hasDerivAt.comp 0 k
  have b := (smoothB'.differentiable (by simp) _).hasDerivAt.comp 0 k
  have d := (line_derivative second.smooth p v).unique
    ((a.mul h.cos).add (b.mul (h.const_mul 2).sin))
  simp only [Function.comp_apply,zero_smul,add_zero] at d
  rw [d]
  unfold xy yy
  ring

noncomputable def i : Plane := (1,0)
noncomputable def j : Plane := (0,1)

noncomputable def det (L : Plane →L[ℝ] Plane) := area (L i) (L j)

noncomputable def jac (t : ℝ) (p : Plane) := det (fderiv ℝ (strip.field t) p)

theorem initial (p : Plane) : strip.field 0 p = (W p,-U p) := by
  rw [strip.zero]
  simp [Recipe.b,strip]

theorem d_initial (p v : Plane) :
    fderiv ℝ (strip.field 0) p v =
      (xy p * v.1 + yy p * v.2,-(xx p * v.1 + xy p * v.2)) := by
  rw [← dW,← dU]
  apply (line_derivative
    (strip.packet.slice (by simpa using strip.pos : |0| < strip.δ)).smooth p v).unique
  simp only [initial]
  exact (line_derivative second.smooth p v).prodMk (line_derivative first.smooth p v).neg

theorem jac_zero (p : Plane) : jac 0 p = xx p*yy p - xy p^2 := by
  simp [jac,det,area,d_initial,i,j]
  ring

end QINilpotent.PaperI.Examples.Contact.Waves

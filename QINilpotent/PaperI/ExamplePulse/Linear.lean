module

public import QINilpotent.PaperI.ExamplePulse.Phase
public import QINilpotent.PaperI.ExampleWaves.Constant

/-! The derivative of the first variation. A central half-turn changes its sign. Averaging a quarter-turn removes the transverse term. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

theorem zero : |(0:ℝ)| < D.δ := by simpa using D.pos

theorem differential (p v : Plane) :
    fderiv ℝ (D.field 0) p v =
      (deriv (deriv A) p.2 * v.2 * sin p.1 + deriv A p.2 * (cos p.1 * v.1),
       2*π*v.2 * (A p.2 * cos p.1) +
       2*π*p.2*(deriv A p.2*v.2*cos p.1 + A p.2*(-sin p.1 * v.1))) := by
  have x := Waves.x_derivative p v
  have y := Waves.y_derivative p v
  have a := (smoothA.differentiable (by simp) _).hasDerivAt.comp 0 y
  have b := (Waves.smoothA'.differentiable (by simp) _).hasDerivAt.comp 0 y
  have h := Waves.line_derivative (D.packet.slice zero).smooth p v
  simp only [initial] at h
  have d := h.unique ((b.mul x.sin).prodMk ((y.const_mul (2*π)).mul (a.mul x.cos)))
  simp only [Function.comp_apply,zero_smul,add_zero] at d
  exact d

theorem opposite (z : ℝ) (p : Plane) (v : V) :
    (D.response 0 z (p.1+π,p.2) v).1 = -(D.response 0 z p v).1 := by
  simp only [Recipe.response_apply,differential,Recipe.ray_apply,cos_add_pi,sin_add_pi]
  ext <;> simp only [Prod.fst_neg,Prod.snd_neg] <;> ring

noncomputable def density (y : ℝ) := y^2 * A y * deriv A y

noncomputable def wedge (z : ℝ) (v : V) (p : Plane) :=
  area (D.field 0 p) (D.response 0 z p v).1

theorem averaged (z : ℝ) (v : V) (hv : v.2 = 0) (p : Plane) :
    wedge z v p + wedge z v (p.1+π/2,p.2) =
      2 * (4 * π^2 * v.1.1 * density p.2) := by
  simp only [wedge,area,initial,Recipe.response_apply,differential,Recipe.ray_apply,
    sin_add_pi_div_two,cos_add_pi_div_two,hv,density]
  simp only [Recipe.b,D]
  linear_combination 8 * π^2 * v.1.1 * p.2^2 * A p.2 * deriv A p.2 * Real.sin_sq_add_cos_sq p.1

end QINilpotent.PaperI.Examples.Pulse

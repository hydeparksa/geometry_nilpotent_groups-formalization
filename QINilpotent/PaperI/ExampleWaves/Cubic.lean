module

public import QINilpotent.PaperI.ExampleWaves.Circle
public import QINilpotent.PaperI.ExampleWaves.Flux

/-! Only one mixed cubic term survives the second-harmonic projection. Four translates suffice to compute it. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

open MeasureTheory

noncomputable def lower (p : Plane) := A p.2 * sin p.1
noncomputable def upper (p : Plane) := -2 * B p.2 * cos (2*p.1)
noncomputable def cubic (p : Plane) := upper p * jac 0 p
noncomputable def density (y : ℝ) := A y * deriv (deriv A) y - deriv A y^2

theorem split (p : Plane) : (strip.field 0 p).2 = lower p + upper p := by
  simp [initial,U,lower,upper]
  ring

@[fun_prop] theorem cubic_cont : Continuous cubic := by
  change Continuous (fun p => cubic p)
  simp only [cubic,upper,jac_zero,xx,xy,yy]
  have hA := (ContDiff.deriv' (by simpa using smoothA' :
      ContDiff ℝ (∞+1) (deriv A))).continuous
  have hB := (ContDiff.deriv' (by simpa using smoothB' :
      ContDiff ℝ (∞+1) (deriv B))).continuous
  have h := smoothA.continuous
  have h' := smoothA'.continuous
  have k := smoothB.continuous
  have k' := smoothB'.continuous
  fun_prop

theorem cubic_period (y : ℝ) : Function.Periodic (fun x => cubic (x,y)) (2*π) := by
  intro x
  simp [cubic,upper,jac_zero,xx,xy,yy,(periodic₂ x).1,(periodic₂ x).2]

theorem half_turn (x y : ℝ) :
    twice π (fun s => cubic (s,y)) x =
      4 * B y * cos (2*x) *
        (A y * deriv (deriv A) y * cos x^2 + deriv A y^2 * sin x^2 +
         4 * B y * deriv (deriv B) y * sin (2*x)^2 + 4 * deriv B y^2 * cos (2*x)^2) := by
  simp only [twice,cubic,upper,jac_zero,xx,xy,yy,
    show 2*(x+π) = 2*x+2*π by ring,cos_add_pi,sin_add_pi,cos_add_two_pi,sin_add_two_pi]
  ring

theorem quarter (y : ℝ) :
    twice (π/2) (twice π (fun s => cubic (s,y))) =
      fun x => (4*density y) * cos (2*x)^2 := by
  funext x
  rw [twice,half_turn,half_turn,show 2*(x+π/2) = 2*x+π by ring,cos_add_pi,sin_add_pi,
    cos_add_pi_div_two,sin_add_pi_div_two,neg_sq,cos_sq x,sin_sq_eq_half_sub x]
  rcases disjoint y with ⟨h,h',_⟩ | ⟨h,_,_⟩
  · simp [h,h',density]
  rw [h,density]
  ring

theorem cubic_mean (y : ℝ) : circle (fun x => cubic (x,y)) = density y / 2 := by
  have hc : Continuous (fun x => cubic (x,y)) := by fun_prop
  have h := twice_mean (twice_cont hc π) (twice_period (cubic_period y) π) (π/2)
  have he (c : ℝ) : circle (fun x => c * cos (2*x)^2) = c * (1/2) := by
    rw [← half_mean,circle,circle,integral_const_mul,mul_left_comm]
  rw [quarter y,he,twice_mean hc (cubic_period y)] at h
  linarith

end QINilpotent.PaperI.Examples.Contact.Waves

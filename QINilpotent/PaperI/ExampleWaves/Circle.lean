module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import QINilpotent.PaperI.ExampleWaves.Average

/-! Computing circular averages by repeated translation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

open MeasureTheory

variable {f : ℝ → ℝ}

noncomputable def twice (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x + f (x+a)

theorem twice_cont (hf : Continuous f) (a : ℝ) : Continuous (twice a f) :=
  hf.add (hf.comp (continuous_id.add continuous_const))

theorem twice_period (h : Function.Periodic f (2*π)) (a : ℝ) :
    Function.Periodic (twice a f) (2*π) := by
  intro x
  rw [twice,h x,add_right_comm,h (x+a)]
  rfl

theorem circle_shift (h : Function.Periodic f (2*π)) (a : ℝ) :
    circle (fun x => f (x+a)) = circle f := by
  have hp : (0:ℝ) ≤ 2*π := by positivity
  simp only [circle,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hp]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π)]
  simpa only [zero_add] using congrArg ((2*π)⁻¹ * ·) (h.intervalIntegral_add_eq a 0)

theorem twice_mean (hf : Continuous f) (h : Function.Periodic f (2*π)) (a : ℝ) :
    circle (twice a f) = 2 * circle f := by
  have hh (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable g (volume.restrict (Ico 0 (2*π))) :=
    hg.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have he : circle (twice a f) = circle f + circle (fun x => f (x+a)) := by
    unfold twice circle
    rw [integral_add (hh _ hf) (hh (fun x => f (x+a)) (hf.comp (continuous_id.add continuous_const))),mul_add]
  rw [he,circle_shift h,two_mul]

theorem half_mean : circle (fun x => cos (2*x)^2) = 1/2 := by
  let f (x : ℝ) := cos (2*x)^2
  have hp : Function.Periodic f (2*π) := fun x => by simp [f,(periodic₂ x).1]
  have hc : Continuous f := by unfold f; fun_prop
  have he : twice (π/4) f = (fun _ => 1) := by
    funext x
    simp [twice,f,show 2*(x+π/4) = 2*x+π/2 by ring,cos_add_pi_div_two,cos_sq_add_sin_sq]
  have hz := twice_mean hc hp (π/4)
  rw [he,circle_const] at hz
  change circle f = _
  linarith

end QINilpotent.PaperI.Examples.Contact.Waves

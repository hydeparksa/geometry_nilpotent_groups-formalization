module

public import QINilpotent.PaperI.ExampleHeis.Chart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-! Plane rotations and their infinitesimal effect on the area form. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

noncomputable def ρ (v : Plane) := v.1^2+v.2^2

noncomputable def rot (a : ℝ) (v : Plane) : Plane :=
  (cos a*v.1-sin a*v.2,sin a*v.1+cos a*v.2)

noncomputable def J (v : Plane) : Plane := (-v.2,v.1)

theorem rot_rot (a : ℝ) (v : Plane) : rot (-a) (rot a v) = v := by
  ext <;> simp [rot]
  · linear_combination v.1 * sin_sq_add_cos_sq a
  linear_combination v.2 * sin_sq_add_cos_sq a

theorem rot_ρ (a : ℝ) (v : Plane) : ρ (rot a v) = ρ v := by
  simp [ρ,rot]
  linear_combination (v.1^2+v.2^2) * sin_sq_add_cos_sq a

theorem rot_area (a u : ℝ) (v w : Plane) :
    area (rot a v) (rot a (w + u • J v)) = area v w + u*ρ v := by
  simp [area,ρ,rot,J]
  linear_combination (v.1*w.2-v.2*w.1+u*(v.1^2+v.2^2))*sin_sq_add_cos_sq a

theorem rot_zero (v : Plane) : rot 0 v = v := by simp [rot]
theorem rot_pi (v : Plane) : rot Real.pi v = -v := by ext <;> simp [rot]

@[fun_prop] theorem continuous_ρ : Continuous ρ := by unfold ρ; fun_prop

theorem deriv_rot {a : ℝ → ℝ} {v : ℝ → Plane} {t u : ℝ} {w : Plane}
    (ha : HasDerivAt a u t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => rot (a s) (v s)) (rot (a t) (w + u • J (v t))) t := by
  have h := ((ha.cos.mul hv.fst).sub (ha.sin.mul hv.snd)).prodMk
    ((ha.sin.mul hv.fst).add (ha.cos.mul hv.snd))
  convert h using 1
  · rfl
  ext <;> simp [rot,J] <;> ring

end QINilpotent.PaperI.Examples.Twist

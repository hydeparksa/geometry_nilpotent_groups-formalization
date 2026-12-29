module

public import QINilpotent.PaperI.EstimateWeight.Bounds
public import QINilpotent.PaperI.EstimateRapid.Uniform
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Normalised dilation of Schwartz tests. It is the pushforward on densities
and so pairs with the pullback on distributions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
namespace GradedScale
variable (A : GradedScale e)
    {r s : ℝ}

noncomputable def push (hr : 0 < r) : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  (r ^ A.dim)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (A.equiv hr.ne').symm

theorem push_apply (hr : 0 < r) (f : 𝓢(L, ℝ)) (x : L) :
    A.push hr f x = (r ^ A.dim)⁻¹ * f (A.act r⁻¹ x) := rfl

theorem push_one (f : 𝓢(L, ℝ)) : A.push zero_lt_one f = f := by
  ext x
  simp [push_apply,A.one]

theorem push_inv (hr : 0 < r) (f : 𝓢(L, ℝ)) (x : L) :
    A.push (inv_pos.mpr hr) f x = r ^ A.dim * f (A.act r x) := by
  rw [push_apply,inv_pow,inv_inv,inv_inv]

theorem push_mul (hr : 0 < r) (hs : 0 < s) (f : 𝓢(L, ℝ)) :
    A.push (mul_pos hr hs) f = A.push hr (A.push hs f) := by
  ext x
  rw [push_apply,push_apply,push_apply,mul_inv_rev,A.mul,mul_pow,mul_inv,mul_assoc]

theorem push_inverse (hr : 0 < r) (f : 𝓢(L, ℝ)) :
    A.push hr (A.push (inv_pos.mpr hr) f) = f := by
  ext x
  rw [push_apply,push_inv A hr,A.inverse hr.ne',inv_mul_cancel_left₀ (by positivity)]

theorem push_cancel (hr : 0 < r) (f : 𝓢(L, ℝ)) :
    A.push (inv_pos.mpr hr) (A.push hr f) = f := by
  ext x
  rw [push_inv A hr,push_apply,A.cancel hr.ne',mul_inv_cancel_left₀ (by positivity)]

theorem push_scale (hr : 0 < r) (f : 𝓢(L, ℝ)) (x : L) :
    A.push hr f (A.act r x) = (r ^ A.dim)⁻¹ * f x := by
  rw [push_apply,A.cancel hr.ne']

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem integral (hr : 0 < r) (u : L → W) :
    (∫ x, u x ∂ν) = ∫ x, r ^ A.dim • u (A.act r x) ∂ν := by
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := A.act r)
    (f' := fun _ => A.act r) ν MeasurableSet.univ
    (fun x _ => (A.act r).hasFDerivAt.hasFDerivWithinAt)
    (show Function.Injective (A.act r) from (A.equiv hr.ne').injective).injOn u
  rw [image_univ,(show Function.Surjective (A.act r) from
    (A.equiv hr.ne').surjective).range_eq,setIntegral_univ,setIntegral_univ] at eq
  simpa only [A.det,abs_of_pos (pow_pos hr _)] using eq

theorem integral_push (hr : 0 < r) (f : 𝓢(L, ℝ)) (u : L → W) :
    (∫ x, A.push hr f x • u x ∂ν) = ∫ x, f x • u (A.act r x) ∂ν := by
  rw [A.integral ν hr]
  simp only [A.push_scale,smul_smul,mul_inv_cancel_left₀ (pow_pos hr A.dim).ne']

end GradedScale

end QINilpotent.PaperI.Estimates

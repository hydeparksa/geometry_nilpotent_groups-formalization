module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! On nonnegative angular frequencies, the level sinc(1) separates the interval below one exactly. No sign choice at zero is needed. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology


namespace Threshold
namespace Frequency
open Real

theorem gain : 0 < sin 1 := sin_pos_of_pos_of_lt_pi one_pos (by linarith [two_le_pi])

theorem gap : 0 < 1 - sin 1 := sub_pos.mpr (sin_lt one_pos)

theorem sinc_low {x : ℝ} (hx : 0 ≤ x) (lt : x < 1) : sin 1 < sinc x := by
  rcases hx.eq_or_lt with rfl | pos
  · rw [sinc_zero]; exact sin_lt one_pos
  rw [sinc_of_ne_zero pos.ne',lt_div_iff₀ pos]
  have h := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩
    ⟨zero_le_one,(by linarith [two_le_pi] : (1:ℝ) ≤ π)⟩
    zero_ne_one (sub_pos.mpr lt) pos
  simpa [mul_comm] using h

theorem sinc_high {x : ℝ} (hx : 1 ≤ x) : sinc x ≤ sin 1 := by
  have pos := zero_lt_one.trans_le hx
  rw [sinc_of_ne_zero pos.ne']
  rcases le_total x π with hx' | hx'
  · have hh := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩ ⟨pos.le,hx'⟩
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)) (inv_nonneg.mpr pos.le)
    simpa [inv_mul_cancel₀ pos.ne',div_eq_inv_mul] using hh
  have p := Real.mul_le_sin zero_le_one (by linarith [two_le_pi] : (1:ℝ) ≤ π/2)
  rw [mul_one] at p
  refine le_trans ?_ p
  rw [div_le_div_iff₀ pos pi_pos]
  linarith [mul_le_mul_of_nonneg_right (sin_le_one x) pi_pos.le]

theorem cos_average (z : ℝ) {r : ℝ} (hr : 0 < r) :
    (2*r)⁻¹ * (∫ t in (0:ℝ)..r, 2 * cos (z*t)) = sinc (|z| * r) := by
  by_cases zero : z = 0
  · simp [zero,intervalIntegral.integral_const]
    field_simp
  have eq : sinc (|z| * r) = sinc (z*r) := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,sinc_neg]
  rw [eq,sinc_of_ne_zero (mul_ne_zero zero hr.ne'),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ zero,integral_cos,mul_zero,sin_zero,sub_zero]
  simp only [smul_eq_mul]
  field_simp

end Frequency

end Threshold

end QINilpotent.PaperI

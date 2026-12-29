module

public import QINilpotent.PaperI.MotionRay.Whole

/-! A power for the error in doubling bounds the full second displacement. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {v f : ℝ → ℝ≥0∞ → ℝ} {a : ℝ}

theorem LinearStart.propagate (start : LinearStart v) (ha : 1 < a) (err : Whole a f)
    (step : ∀ t : ℝ, 0 < t → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      v (2*t) p ≤ 2*v t p + f t p) : Cost a v := by
  obtain ⟨K,hK,k⟩ := start
  obtain ⟨L,hL,l⟩ := err
  have hc : 0 < (2:ℝ)^a-2 := sub_pos.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1:ℝ) < 2) ha)
  have hc' := hL.scale (inv_nonneg.mpr hc.le)
  refine ⟨_,hK.add hc',fun t ht p hp he => ?_⟩
  have hs : ∀ r : ℝ, 0 < r → v (2*r) p ≤
      2 * v r p + (2^a-2) * ((2^a-2)⁻¹ * L p) * r^a := by
    intro r hr
    rw [mul_inv_cancel_left₀ hc.ne']
    exact (step _ hr _ hp he).trans (add_le_add le_rfl (l _ hr _ hp he))
  have hh := doubling_estimate (hc'.nonneg p) (k p hp he) hs t (by linarith)
  rw [add_mul]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht ha.le)
      (hK.nonneg p)) le_rfl)

end QINilpotent.PaperI.Scaling

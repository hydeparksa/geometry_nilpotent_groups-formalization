module

public import QINilpotent.PaperI.BoxBalls.Local

/-! The lower radius restriction permits the fixed inward ratio 1/32 at every dyadic step. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {κ R t r z z' a u σ : ℝ} {m n j : ℕ}

theorem aspect_inv_pow (j k : ℕ) :
    (aspectAt j)⁻¹ ^ k = ((1:ℝ) / 2^k)^j := by
  rw [aspectAt,inv_pow,← pow_mul,mul_comm j,pow_mul,one_div,inv_pow]

theorem BoxRange.shrink (h : BoxRange κ R t r z) (hk : κ ≤ 1/5)
    (hj : 0 < j) (ht : aspectAt j ≤ t) (base : z'*t ≤ 2*R^4) :
    BoxRange κ R (t*(aspectAt j)⁻¹) (r*((1:ℝ)/32)^j) z' := by
  have hp := aspect_pos j
  have hg := aspect_ge j
  refine h.change hg ht ?_ ?_ ?_
  · have l : (5:ℝ) ≤ 1/κ := (le_div_iff₀ h.pos).mpr (by linarith)
    refine (Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hp)
      (inv_le_one_of_one_le₀ hg) l).trans_eq ?_
    norm_cast
    simpa [show (2:ℝ)^5 = 32 from by norm_num] using aspect_inv_pow j 5
  · exact (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)).trans (one_le_pow₀ hg)
  · have a : 2 ≤ aspectAt j := by
      simpa only [aspectAt,pow_one] using aspect_mono (show 1 ≤ j from hj)
    exact base.trans (mul_le_mul_of_nonneg_right a (by positivity))

end QINilpotent.PaperI.Geometry

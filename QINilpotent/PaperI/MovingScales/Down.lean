module

public import QINilpotent.PaperI.MovingScales.Two

/-! Descending the upper geometric sequence to meet the lower one. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

namespace Radii

variable {m d : ℕ} {κ R : ℝ} (s : Spacing m d κ)

theorem high_step (R : ℝ) (d k : ℕ) (i : Fin m) :
    high d R (k+1) i = high d R k i * (2^i.val / 2^d) := by
  rw [high_eq, high_eq,pow_succ,mul_pow,mul_pow]
  ring

include s

theorem downwards {k : ℕ} (h : width d ^ (k+1) ≤ R) :
    Jump (high (m := m) d R (k+1)) (high d R k) R κ (width d) ((2:ℝ)^(k+1))⁻¹ := by
  have hr := lt_of_lt_of_le (pow_pos (zero_lt_one.trans (wide s)) _) h
  have hp (i : Fin m) : 0 ≤ high d R k i := by rw [high_eq]; positivity
  refine jump s (one_le_pow₀ (by norm_num)) ((le_div_iff₀ (by positivity)).mpr
    ((width_pow d (k+1)).symm.le.trans h)) (div_mul_cancel₀ _ (by positivity)).le
    (wide s).le ?_ ?_
  · intro i
    change high d R (k+1) i ≤ high d R k i
    rw [high_step]
    exact mul_le_of_le_one_right (hp i) ((div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (i.isLt.le.trans s.width)))
  · intro i
    change high d R k i ≤ width d * high d R (k+1) i
    rw [high_step,mul_left_comm]
    apply le_mul_of_one_le_right (hp _)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,width,pow_add]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end Radii

end QINilpotent.PaperI.Moving

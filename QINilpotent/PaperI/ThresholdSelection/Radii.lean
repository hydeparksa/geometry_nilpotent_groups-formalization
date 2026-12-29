module

public import QINilpotent.PaperI.ThresholdSelection.Upper

/-! The square of the geometric kernel is the ratio of the two square-root radii. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

open Real
variable {w : ℝ → ℝ} {l : ℝ} (hw : Envelope w) (hl : 1 < l)

noncomputable def fourth (l : ℝ) := (√(√l))⁻¹
noncomputable def cap (w : ℝ → ℝ) (l : ℝ) (i : ℕ) :=
  min 1 (w (l^i) / √(l^i))

include hl

theorem fourth_pos : 0 < fourth l := by
  have hp := zero_lt_one.trans hl
  unfold fourth
  positivity

theorem fourth_lt : fourth l < 1 := by
  have hs : 1 < √l := by simpa using sqrt_lt_sqrt zero_le_one hl
  exact inv_lt_one_of_one_lt₀ (by simpa using sqrt_lt_sqrt zero_le_one hs)

theorem power_root (k : ℕ) : (√l)^k = √(l^k) := by
  have hp := zero_lt_one.trans hl
  have he : ((√l)^k)^2 = l^k := by
    rw [← pow_mul,mul_comm k,pow_mul,sq_sqrt hp.le]
  exact (sqrt_sq (by positivity : 0 ≤ (√l)^k)).symm.trans (congrArg sqrt he)

theorem ratio {i k : ℕ} (h : i ≤ k) :
    decay (fourth l) i k ^ 2 = √(l^i) / √(l^k) := by
  have hp := zero_lt_one.trans hl
  rw [decay,gap,show i-k = 0 by omega,zero_add,← pow_mul,mul_comm (k-i),pow_mul,
    fourth,inv_pow,sq_sqrt (sqrt_nonneg _),inv_pow,pow_sub₀ _ (by positivity) h,
    mul_inv_rev,inv_inv,div_eq_mul_inv,power_root hl,power_root hl]

theorem kernel_min (i k : ℕ) :
    decay (fourth l) i k ^ 2 * √(l^i) * √(l^k) = min (l^i) (l^k) := by
  have hp := zero_lt_one.trans hl
  rcases le_total i k with h|h
  · rw [ratio hl h,min_eq_left (pow_le_pow_right₀ hl.le h),mul_right_comm,
      div_mul_cancel₀ _ (by positivity),← sq,sq_sqrt (by positivity)]
  rw [decay_comm,ratio hl h,min_eq_right (pow_le_pow_right₀ hl.le h),
    div_mul_cancel₀ _ (by positivity),← sq,sq_sqrt (by positivity)]

theorem cost_eq {a : ℝ} (ha : 0 ≤ a) (i k : ℕ) :
    √(a / l^i) * min (l^i) (l^k) = (√a * decay (fourth l) i k ^ 2) * √(l^k) := by
  have hp := zero_lt_one.trans hl
  rw [sqrt_div ha,← kernel_min hl]
  field_simp

include hw

theorem small (i : ℕ) : 0 < cap w l i ∧ cap w l i ≤ 1 := by
  have hp := zero_lt_one.trans hl
  exact ⟨lt_min zero_lt_one (div_pos (hw.pos (one_le_pow₀ hl.le)) (by positivity)),min_le_left _ _⟩

omit hw in
theorem cap_eq (i : ℕ) :
    cap w l i * √(l^i) = min (w (l^i)) (√(l^i)) := by
  have hp := zero_lt_one.trans hl
  rw [cap,min_mul_of_nonneg _ _ (by positivity),one_mul,
    div_mul_cancel₀ _ (by positivity),min_comm]

end Selection

end Threshold

end QINilpotent.PaperI

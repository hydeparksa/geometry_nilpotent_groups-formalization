module

public import QINilpotent.PaperI.MovingFibre.Expander

/-! The gain lost by enlarging one letter is bounded solely in terms of the nilpotency class. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

noncomputable def gain (n : ℕ) (ν : ℝ) := ν / (n+1)

theorem gain_pos (n : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 < gain n ν := by
  unfold gain
  positivity

theorem gain_le (n : ℕ) {ν : ℝ} (hν : 0 < ν) : gain n ν ≤ ν :=
  div_le_self hν.le (by simp)

theorem short_side {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ 1) (δ : ℝ) :
    |s * (r/r^δ)| ≤ r^(1-δ) := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < r/r^δ),Real.rpow_sub hr,Real.rpow_one]
  exact mul_le_of_le_one_left (by positivity) hs

theorem long_side {r s : ℝ} (hr : 1 ≤ r) (hs : |s| ≤ 1) (n : ℕ)
    {ν : ℝ} (hp : 0 < ν) (hn : ν < 1) :
    (1+|s * ((r/r^(gain n ν)) * (r^(gain n ν))^n)|)^(1-ν) ≤
      (2:ℝ)^(1-ν) * r^(1-gain n ν) := by
  let δ := gain n ν
  have hd : 0 < δ := gain_pos n hp
  have hr' := zero_lt_one.trans_le hr
  have he : δ * (n+1) = ν := div_mul_cancel₀ _ (by positivity)
  have he' : (1 + δ*(n:ℝ)) * (1-ν) ≤ 1-δ := by
    nlinarith [mul_nonneg (mul_nonneg hd.le (Nat.cast_nonneg n)) hp.le]
  have h₀ : |s * ((r/r^δ)*(r^δ)^n)| ≤ r^(1+δ*(n:ℝ)) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (r/r^δ)*(r^δ)^n),
      Real.rpow_add hr',Real.rpow_one,Real.rpow_mul_natCast hr'.le]
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      (mul_le_mul_of_nonneg_right (div_le_self hr'.le (Real.one_le_rpow hr hd.le)) (by positivity))
  have h₁ := Real.one_le_rpow hr (by positivity : 0 ≤ 1+δ*(n:ℝ))
  have hl := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|s * ((r/r^δ)*(r^δ)^n)|)
    (by linarith : 1+|s * ((r/r^δ)*(r^δ)^n)| ≤ 2*r^(1+δ*(n:ℝ))) (by linarith : 0 ≤ 1-ν)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hr'.le] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr he')
    (by positivity))

end QINilpotent.PaperI.Moving

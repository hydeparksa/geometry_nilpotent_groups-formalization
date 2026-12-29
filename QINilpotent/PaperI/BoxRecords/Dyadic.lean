module

public import QINilpotent.PaperI.BoxRecords.Window

/-! The threshold grows like a half power of the record factor at a prescribed initial index. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {κ R t r z σ d C : ℝ} {m n j : ℕ}

noncomputable def aspectAt (m : ℕ) : ℝ := 2^m

theorem aspect_ge (m : ℕ) : 1 ≤ aspectAt m := one_le_pow₀ (by norm_num)

theorem aspect_pos (m : ℕ) : 0 < aspectAt m := zero_lt_one.trans_le (aspect_ge m)

theorem aspect_mono (h : j ≤ m) : aspectAt j ≤ aspectAt m :=
  pow_le_pow_right₀ (by norm_num) h

theorem aspect_large : Tendsto aspectAt atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem aspect_succ (m : ℕ) : aspectAt (m+1) = aspectAt m * 2 := pow_succ _ _

theorem aspect_sub (h : j ≤ m) : aspectAt (m-j) = aspectAt m * (aspectAt j)⁻¹ := by
  rw [← div_eq_mul_inv,eq_div_iff (aspect_pos _).ne']
  unfold aspectAt
  rw [← pow_add,Nat.sub_add_cancel h]

noncomputable def bar (C σ : ℝ) (n : ℕ) := C * aspectAt n ^ (σ/2)

theorem bar_ge (hc : 0 ≤ C) (hs : 0 < σ) (n : ℕ) : C ≤ bar C σ n :=
  le_mul_of_one_le_right hc (Real.one_le_rpow (aspect_ge n) (half_pos hs).le)

theorem bar_large (hc : 0 < C) (hs : 0 < σ) : Tendsto (bar C σ) atTop atTop :=
  ((tendsto_rpow_atTop (half_pos hs)).comp aspect_large).const_mul_atTop hc

theorem bar_small (hc : 0 ≤ C) (hs : 0 < σ) (h : n ≤ m) :
    bar C σ n * aspectAt m ^ (-σ) ≤ C * aspectAt n ^ (-(σ/2)) := by
  have hp := aspect_pos n
  have hh : aspectAt m ^ (-σ) ≤ aspectAt n ^ (-σ) := by
    rw [Real.rpow_neg (aspect_pos m).le,Real.rpow_neg hp.le]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hp.le (aspect_mono h) hs.le)
  rw [bar,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_) hc
  rw [← Real.rpow_add hp]
  congr 1
  ring

end QINilpotent.PaperI.Geometry

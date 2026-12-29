module

public import QINilpotent.PaperI.VariationLaw.Uniform

/-! The two-thirds power of the parameter distance controls the first increments. Its square is superlinear. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {s t a b d : ℝ}

noncomputable def scale (s t : ℝ) := (dist s t)^(2/3:ℝ)

theorem scale_nonneg (s t : ℝ) : 0 ≤ scale s t := by unfold scale; positivity

theorem scale_mono (h : dist a b ≤ dist s t) : scale a b ≤ scale s t :=
  Real.rpow_le_rpow dist_nonneg h (by norm_num)

theorem scale_le_one (h : dist s t ≤ 1) : scale s t ≤ 1 :=
  Real.rpow_le_one dist_nonneg h (by norm_num)

theorem dist_le_scale (h : dist s t ≤ 1) : dist s t ≤ scale s t := by
  rcases dist_nonneg (x := s) (y := t) |>.eq_or_lt with he|hp
  · exact he.ge.trans (scale_nonneg s t)
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hp h (by norm_num))

theorem scale_sq (s t : ℝ) : scale s t ^ 2 = dist s t ^ (4/3:ℝ) := by
  rw [scale,sq,← Real.rpow_add_of_nonneg dist_nonneg (by norm_num) (by norm_num)]
  congr 1
  norm_num

theorem scale_half (h : dist a b = dist s t / 2) :
    scale a b ^ 2 = (1/2:ℝ)^(4/3:ℝ) * scale s t ^ 2 := by
  rw [scale_sq,scale_sq,h,div_eq_inv_mul,← one_div,Real.mul_rpow (by norm_num) dist_nonneg]

end QINilpotent.PaperI.Geometry.Variation

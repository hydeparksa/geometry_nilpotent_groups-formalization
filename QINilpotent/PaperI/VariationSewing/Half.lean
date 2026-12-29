module

public import QINilpotent.PaperI.VariationSewing.Scale

/-! Bisect a short interval. The sum of the two squared scales contracts strictly. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {s t a b d : ℝ}
variable {S : Set ℝ}

structure Short (S : Set ℝ) (s t : ℝ) : Prop where
  left : s ∈ S
  right : t ∈ S
  small : dist s t ≤ 1

theorem left_dist (s t : ℝ) : dist s (midpoint ℝ s t) = dist s t / 2 := by
  rw [dist_left_midpoint,Real.norm_of_nonneg (by norm_num),div_eq_inv_mul]

theorem right_dist (s t : ℝ) : dist (midpoint ℝ s t) t = dist s t / 2 := by
  rw [dist_midpoint_right,Real.norm_of_nonneg (by norm_num),div_eq_inv_mul]

theorem Short.halves (h : Short S s t) (cv : Convex ℝ S) :
    Short S s (midpoint ℝ s t) ∧ Short S (midpoint ℝ s t) t := by
  have hm := cv.midpoint_mem h.left h.right
  have he := (half_le_self (dist_nonneg (x := s) (y := t))).trans h.small
  exact ⟨⟨h.left,hm,(left_dist s t).le.trans he⟩,⟨hm,h.right,(right_dist s t).le.trans he⟩⟩

noncomputable def ratio : ℝ := 2 * (1/2:ℝ)^(4/3:ℝ)

theorem ratio_nonneg : 0 ≤ ratio := by unfold ratio; positivity

theorem ratio_lt : ratio < 1 := by
  have lt := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num : (1:ℝ) < 4/3)
  rw [Real.rpow_one] at lt
  unfold ratio
  linarith

end QINilpotent.PaperI.Geometry.Variation

module

public import QINilpotent.PaperI.ExampleStrips.Costs

/-! After subtracting the cubic term the error has order four in the time. For a broad strip it gains the ratio of the cut radius to the width. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (proj_norm radius radius_one)
open Threshold.Frequency (factor factor_pos)

namespace Pattern
variable (P : Pattern)


theorem difference {C : ℝ} (b : Bounds C) (k j : ℕ) {z : ℝ}
    (wide : R k ≤ z ∨ 2*radius j ≤ z) :
    |P.term j k - P.lead j k| ≤ (factor+2) * C^2 * P.mass k * P.t k^4 * z := by
  obtain ⟨f,g,a,d,m⟩ := P.costs b k
  have hc := zero_le_one.trans b.ge
  have ht := P.nonneg k
  have hf := factor_pos
  have hr := pos k
  have hj := radius_one j
  have hz : 0 ≤ z := by rcases wide with h | h <;> linarith
  have first : R k * ‖P.cut j (P.F k - P.F₀ k)‖ ≤
      ((factor + 1)*z) * (√(P.mass k) * (C * P.t k)) := by
    rcases wide with h | h
    · exact mul_le_mul (by nlinarith) ((P.projection j _).trans a)
        (norm_nonneg _) (by positivity)
    exact (P.inverse k j).trans (mul_le_mul (by nlinarith) m (norm_nonneg _) (by positivity))
  have second : R k * ‖P.cut j (P.F₀ k)‖ ≤ z * (√(P.mass k) * C) := by
    by_cases h : R k ≤ z
    · exact mul_le_mul h ((P.projection j _).trans f) (norm_nonneg _) hz
    rw [P.discarded k j (lt_of_le_of_lt (wide.resolve_left h) (lt_of_not_ge h)),
      norm_zero,mul_zero]
    positivity
  have h₁ := mul_le_mul first g (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul second d (norm_nonneg _) (by positivity)
  rw [term,lead,← mul_sub,mul_comm (R k),mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg ht _)]
  rw [show ⟪P.cut j (P.F k),P.J k⟫ - ⟪P.cut j (P.F₀ k),P.J₀ k⟫ =
    ⟪P.cut j (P.F k - P.F₀ k),P.J k⟫ + ⟪P.cut j (P.F₀ k),P.J k - P.J₀ k⟫ by
      rw [map_sub,inner_sub_left,inner_sub_right]; ring]
  rw [abs_mul,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))) hr.le)
    (pow_nonneg ht _)).trans ?_
  rw [mul_add (R k),← mul_assoc,← mul_assoc (R k)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_nonneg ht _)).trans (le_of_eq ?_)
  have hm := Real.sq_sqrt (P.mass_pos k).le
  linear_combination ((factor+2)*C^2*P.t k^4*z)*hm

end Pattern

end QINilpotent.PaperI.Examples.Strips

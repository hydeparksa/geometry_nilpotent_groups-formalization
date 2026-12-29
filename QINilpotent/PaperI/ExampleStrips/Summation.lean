module

public import QINilpotent.PaperI.ExampleStrips.Weighted
public import QINilpotent.PaperI.ExampleStrips.Times

/-! Summing the strip errors and passing to the actual second marking. The constants are independent of the decay exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (radius)

noncomputable def cost (C : ℝ) := errorCost C * (2*width)^4 * 11

theorem cost_pos {C : ℝ} (b : Bounds C) : 0 < cost C := by
  have := errorCost_pos b
  have := width_pos
  unfold cost
  positivity

namespace Pattern
variable {P : Pattern} {C a ε : ℝ} (b : Bounds C) (T : P.Times ε a)

include b T

theorem Times.sum_error {j n : ℕ} (hj : 1 ≤ j) (hn : centre j < n) :
    |(∑ k ∈ Finset.range n, P.term j k) +
      P.L.C * Waves.energyA * ε^3 * R (centre j) ^ (1/2 - 3*a)| ≤
      Strips.cost C * P.L.C * ε^4 * R (centre j) ^ (1/2 - 4*a) := by
  let k := centre j
  let K := errorCost C * P.L.C * (2*width*P.t k)^4
  have he := errorCost_pos b
  have hp := P.L.pos
  have hk : 0 ≤ K := by unfold K; positivity
  have h (i : ℕ) : |P.term j i - P.lead j i| ≤ K * weight j i := by
    by_cases h : width * R i < radius j
    · rw [P.inactive _ _ h,abs_zero]
      exact mul_nonneg hk (weight_pos _ _)
    exact (P.weighted_difference b _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.nonneg _) (T.compare hj (le_of_not_gt h)) 4)
      (by positivity)) (weight_pos j i))
  have hl := P.lead_sum j n hj hn
  have hc : radius j ≤ R k := by rw [radius_eq hj]; exact (at_centre j hj).1.le
  have H := (Finset.abs_sum_le_sum_abs (fun i => P.term j i - P.lead j i) (Finset.range n)).trans
    (Finset.sum_le_sum (fun i _ => h i))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hl,sub_neg_eq_add,mul_assoc _ (√(R _)),T.power] at H
  have hi := H.trans (mul_le_mul_of_nonneg_left (sum_weight hc hn.le) hk)
  unfold K k at hi
  unfold Strips.cost
  have h4 := T.power (centre j) 4
  norm_num at hi h4
  convert hi using 1
  · congr 1
    ring
  linear_combination - (errorCost C*P.L.C*(2*width)^4*11)*h4

theorem Times.estimate {j : ℕ} (hj : 1 ≤ j) {z : Values Plane (Hilbert P.L.μ)}
    (h : Plain e (P.L.standard j) (P.change.original O) z) :
    |P.q z X + P.L.C * Waves.energyA * ε^3 * R (centre j) ^ (1/2 - 3*a)| ≤
      Strips.cost C * P.L.C * ε^4 * R (centre j) ^ (1/2 - 4*a) := by
  refine le_of_tendsto ((P.standard_X j h).add_const _).abs ?_
  filter_upwards [eventually_gt_atTop (centre j)] with n hn using T.sum_error b hj hn

end Pattern

end QINilpotent.PaperI.Examples.Strips

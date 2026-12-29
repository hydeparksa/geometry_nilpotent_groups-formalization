module

public import QINilpotent.PaperI.ExampleStrips.Arithmetic
public import QINilpotent.PaperI.ExampleStrips.Difference

/-! Converting the two termwise bounds into a single summable weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (proj_norm radius radius_one)
open Threshold.Frequency (factor factor_pos)

noncomputable def errorCost (C : ℝ) := (factor + 2) * C^2

theorem errorCost_pos {C : ℝ} (b : Bounds C) : 0 < errorCost C := by
  have := factor_pos
  have := zero_lt_one.trans_le b.ge
  unfold errorCost
  positivity

namespace Pattern
variable (P : Pattern)


theorem weighted_difference {C : ℝ} (b : Bounds C) (k j : ℕ) :
    |P.term j k - P.lead j k| ≤
      errorCost C * P.L.C * P.t k^4 * weight j k := by
  have a := P.difference b k j (z := R k) (.inl le_rfl)
  have d := P.difference b k j (z := 2*radius j) (.inr le_rfl)
  have hc := errorCost_pos b
  have hp := P.L.pos
  have r := Real.sqrt_pos.mpr (pos k)
  rw [weight,mul_min_of_nonneg _ _ (by positivity)]
  unfold mass at a d
  rw [Real.rpow_neg (pos k).le,← Real.sqrt_eq_rpow] at a d
  unfold errorCost
  refine le_min (a.trans (le_of_eq ?_)) (d.trans (le_of_eq ?_))
  · field_simp
    rw [Real.sq_sqrt (pos _).le]
    ring
  ring

theorem inactive (k j : ℕ) (h : width * R k < radius j) :
    P.term j k - P.lead j k = 0 := by
  have he : ¬(radius j < R k ∧ R k ≤ 2*radius j) :=
    fun a => ((le_mul_of_one_le_left (pos k).le width_one).trans h.le).not_gt a.1
  rw [P.narrow k j h,P.lead_eq,ite_eq_right he,sub_zero]

end Pattern

end QINilpotent.PaperI.Examples.Strips

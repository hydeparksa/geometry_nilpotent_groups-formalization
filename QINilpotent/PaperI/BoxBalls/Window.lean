module

public import QINilpotent.PaperI.BoxBalls.Cancel

/-! At an earlier aspect ratio both extreme choices of relative radius are admissible. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {κ R t r z z' a u σ : ℝ} {m n j : ℕ}

theorem BoxRange.change (h : BoxRange κ R t r z) (hu : 1 ≤ u) (ht : u ≤ t)
    (lo : (u⁻¹)^(1/κ) ≤ a) (hi : a ≤ u^4) (base : z'*t ≤ u*R^4) :
    BoxRange κ R (t*u⁻¹) (r*a) z' := by
  have hp := zero_lt_one.trans_le hu
  have hr := h.rpos
  have hs := h.tpos
  refine ⟨h.pos,h.height,by rw [← div_eq_mul_inv]; exact (one_le_div hp).mpr ht,?_,?_,?_⟩
  · rw [Real.mul_rpow hs.le (by positivity),← mul_assoc]
    exact mul_le_mul h.lower lo (by positivity) hr.le
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hr.le)
      (by positivity : 0 ≤ (t*u⁻¹)^4)).trans ?_
    rw [show r*u^4*(t*u⁻¹)^4 = r*t^4 by field_simp]
    exact h.upper
  · rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hp,mul_comm (R^4)]
    exact base

theorem BoxRange.grow (h : BoxRange κ R t r z) (hu : 1 ≤ u) (ht : u ≤ t) :
    BoxRange κ R (t*u⁻¹) (r*u^4) z := by
  have hp := h.pos
  exact h.change hu ht
    ((Real.rpow_le_one (by have := zero_lt_one.trans_le hu; positivity)
      (inv_le_one_of_one_le₀ hu) (by positivity)).trans (one_le_pow₀ hu))
    le_rfl (h.base.trans (le_mul_of_one_le_left (by positivity) hu))

end QINilpotent.PaperI.Geometry

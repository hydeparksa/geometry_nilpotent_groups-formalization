module

public import QINilpotent.PaperI.BoxDomain.Doubling

/-! The admissible radii and centres of equation (boxes), written without denominators. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {κ R t r z σ d C : ℝ} {m n j : ℕ}

structure BoxRange (κ R t r z : ℝ) : Prop where
  pos : 0 < κ
  height : 1 ≤ R
  aspect : 1 ≤ t
  lower : R * t^(1/κ) ≤ r
  upper : r * t^4 ≤ R^2
  base : z * t ≤ R^4

namespace BoxRange
variable (h : BoxRange κ R t r z)
include h

theorem hpos : 0 < R := zero_lt_one.trans_le h.height

theorem tpos : 0 < t := zero_lt_one.trans_le h.aspect

theorem lo : R ≤ r :=
  (le_mul_of_one_le_right h.hpos.le
    (Real.one_le_rpow h.aspect (by have := h.pos; positivity))).trans h.lower

theorem rpos : 0 < r := h.hpos.trans_le h.lo

theorem hi : r ≤ R^2 :=
  (le_mul_of_one_le_right h.rpos.le (one_le_pow₀ h.aspect)).trans h.upper

theorem centre (hz : 0 ≤ z) : z ≤ R^4 :=
  (le_mul_of_one_le_right hz h.aspect).trans h.base

theorem aspect_le : t ≤ r^κ := by
  have hh := h.pos
  have hw : t^(1/κ) ≤ r := (le_mul_of_one_le_left
    (Real.rpow_nonneg h.tpos.le _) h.height).trans h.lower
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg h.tpos.le _) hw hh.le
  rwa [← Real.rpow_mul h.tpos.le,one_div,inv_mul_cancel₀ hh.ne',Real.rpow_one] at ht

theorem half (ht : 2 ≤ t) (hz : 0 ≤ z) : BoxRange κ R (t/2) (r*2) z := by
  have hp := h.pos
  have hr := h.hpos
  have hr' := h.rpos
  have hp' := h.tpos
  refine ⟨hp,h.height,by linarith,?_,?_,?_⟩
  · have le := Real.rpow_le_rpow (by positivity : 0 ≤ t/2) (half_le_self hp'.le)
      (by positivity : 0 ≤ 1/κ)
    exact (mul_le_mul_of_nonneg_left le hr.le).trans (h.lower.trans (by linarith))
  · rw [show r*2*(t/2)^4 = (r*t^4)/8 by ring]
    exact (div_le_self (by positivity) (by norm_num)).trans h.upper
  · exact (mul_le_mul_of_nonneg_left (half_le_self hp'.le) hz).trans h.base

end BoxRange

end QINilpotent.PaperI.Geometry

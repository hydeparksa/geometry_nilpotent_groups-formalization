module

public import QINilpotent.PaperI.BoxInward.Radii

/-! Interpolation of the geometric estimates with a constant independent of the distance. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric



theorem inward_interpolation {ρ d E B : ℝ} (hd : 0 < d) (hle : d ≤ ρ) (hB : 0 < B)
    (est : ∀ j : ℕ, d ≤ ρ * (1/64)^j → E ≤ B * (1/16)^j) :
    E ≤ B*16 / ρ^(2/3:ℝ) * d^(2/3:ℝ) := by
  obtain ⟨j,hj,h⟩ := inward_radii hd hle
  have hp := hd.trans_le hle
  have g := Real.rpow_le_rpow (by positivity) h.le (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.mul_rpow hp.le (by positivity),inward_power,pow_succ] at g
  refine (est j hj).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left g hB.le]

end QINilpotent.PaperI.Geometry

module

public import QINilpotent.PaperI.ListLevel.Holder

/-! Absorbing the maximal tail costs a polynomial in the moment exponent.
The relative loss is chosen as the reciprocal of the exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

noncomputable def stretch (a : ℝ) := 1 + 1 / a

theorem stretch_ge (ha : 0 < a) : 1 ≤ stretch a :=
  le_add_of_nonneg_right (by positivity)

theorem stretch_pos (ha : 0 < a) : 0 < stretch a :=
  zero_lt_one.trans_le (stretch_ge ha)

theorem stretch_pow (ha : 2 < a) : stretch a ^ (a - 2) ≤ Real.exp 1 := by
  have ha0 : 0 < a := by linarith
  apply (Real.rpow_le_rpow_of_exponent_le (stretch_ge ha0) (by linarith : a - 2 ≤ a)).trans
  rw [Real.rpow_def_of_pos (stretch_pos ha0)]
  have l := Real.log_le_sub_one_of_pos (stretch_pos ha0)
  rw [Real.exp_le_exp]
  apply (mul_le_mul_of_nonneg_right l ha0.le).trans
  simp [stretch,ha0.ne']

theorem absorb {x y z : ℝ} (ha : 2 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 ≤ C)
    (e : x ^ a ≤ ((1 + a) * C) ^ 2 * (z ^ 2 * (stretch a * (x+y)) ^ (a-2))) :
    x ≤ a * y + (1+a) * C * Real.exp 1 * z := by
  have ha0 : 0 < a := by linarith
  rcases le_or_gt x (a*y) with low|high
  · exact low.trans (le_add_of_nonneg_right (by positivity))
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) high
  have hs := stretch_pos ha0
  have h : x+y ≤ stretch a * x := by
    rw [stretch,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add le_rfl ((le_div_iff₀' ha0).mpr high.le)
  have w : (stretch a * (x+y)) ^ (a-2) ≤ Real.exp 1 * (Real.exp 1 * x ^ (a-2)) := by
    rw [Real.mul_rpow hs.le (by positivity)]
    apply mul_le_mul (stretch_pow ha) _ (by positivity) (by positivity)
    apply (Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr ha.le)).trans
    rw [Real.mul_rpow hs.le hx]
    exact mul_le_mul_of_nonneg_right (stretch_pow ha) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  apply (sq_le_sq₀ hx (by positivity)).mp
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx0 (a-2))
  rw [power_add_two hx ha]
  exact e.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (sq_nonneg _))
    (sq_nonneg _)).trans (by ring_nf; exact le_rfl))

end QINilpotent.PaperI.Transfer

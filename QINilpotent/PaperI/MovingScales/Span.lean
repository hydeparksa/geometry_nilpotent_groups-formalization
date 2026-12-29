module

public import QINilpotent.PaperI.MovingScales.Down

/-! The two tails of a telescoping sequence have summable costs. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

namespace Radii

variable {m d : ℕ} {κ R : ℝ} (s : Spacing m d κ)

include s

theorem span (J : (Fin m → ℝ) → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (step : ∀ {q u δ}, Jump q u R κ (width d) δ → |J u - J q| ≤ B * δ)
    {k : ℕ} (h : width d ^ k ≤ R) :
    |J (high d R k) - J (low d k)| ≤ 4 * B * ((2:ℝ)^k)⁻¹ := by
  obtain ⟨M,hM,hM'⟩ := exists_nat_pow_near ((one_le_pow₀ (wide s).le).trans h) (wide s)
  have hk : k ≤ M := Nat.lt_succ_iff.mp
    ((pow_right_strictMono₀ (wide s)).lt_iff_lt.mp (h.trans_lt hM'))
  clear h
  induction hk using Nat.decreasingInduction with
  | self =>
    exact (step (middle s hM hM'.le)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  | of_succ j hj ih =>
    have h₀ := (pow_le_pow_right₀ (wide s).le hj.le).trans hM
    have h₁ := (pow_le_pow_right₀ (wide s).le hj).trans hM
    refine (abs_sub_le _ (J (high d R (j+1))) _).trans ((add_le_add (step (downwards s h₁))
      ((abs_sub_le _ (J (low d (j+1))) _).trans (add_le_add ih (step (upwards s h₀))))).trans ?_)
    rw [pow_succ,mul_inv_rev]
    have := mul_nonneg hb (show 0 ≤ ((2:ℝ)^j)⁻¹ by positivity)
    linarith

end Radii

end QINilpotent.PaperI.Moving

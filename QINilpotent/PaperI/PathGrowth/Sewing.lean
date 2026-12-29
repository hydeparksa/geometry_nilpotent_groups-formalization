module

public import QINilpotent.PaperI.PathGrowth.Bisection

/-! Geometric summation of a defect estimate of order strictly greater than one. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {f g : I → Ω → ℝ}

namespace Bisection

theorem positive_gap (ha : 1 < a) : 0 < 1 - 2 * (1/2 : ℝ) ^ a := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ha
  rw [Real.rpow_one] at h
  linarith

theorem half_bound {B M R : ℝ} (hR : 0 ≤ R)
    (h : M ≤ (1 - 2 * (1/2 : ℝ) ^ a) * B) :
    B * (R/2)^a + B * (R/2)^a + M * R^a ≤ B * R^a := by
  rw [show R / 2 = 1/2 * R by ring,Real.mul_rpow (by norm_num) hR]
  linarith only [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR a)]

variable (D : Bisection μ I)

theorem induction_half {P : I → ℝ → Prop}
    (small : ∀ i R, 1 ≤ R → D.size i ≤ R → R ≤ 2 → P i R)
    (large : ∀ i R, 2 < R → D.size i ≤ R →
      P (D.left i) (R/2) → P (D.right i) (R/2) → P i R) :
    ∀ i R, 1 ≤ R → D.size i ≤ R → P i R := by
  have bound (n : ℕ) : ∀ i R, 1 ≤ R → D.size i ≤ R → R ≤ 2 ^ n → P i R := by
    induction n with
    | zero =>
      intro i R hR hi h
      exact small i R hR hi (h.trans (by norm_num))
    | succ n ih =>
      intro i R hR hi h
      rcases le_or_gt R 2 with hs | hs
      · exact small i R hR hi hs
      rw [pow_succ] at h
      have h' : R/2 ≤ 2 ^ n := by linarith
      exact large i R hs hi (ih _ _ (by linarith) ((D.first i).trans (by linarith)) h')
        (ih _ _ (by linarith) ((D.second i).trans (by linarith)) h')
  intro i R hR hi
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  exact bound n i R hR hi hn.le

end Bisection

end QINilpotent.PaperI.Detection

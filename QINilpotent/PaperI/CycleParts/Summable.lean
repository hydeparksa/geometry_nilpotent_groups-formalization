module

public import QINilpotent.PaperI.CycleParts.Bound
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Summable endpoint errors at radius eight to the power n. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {m : ℝ} {A B : ℕ → ℝ}

theorem cost_le (hm : 0 ≤ m) (r A B : ℝ) :
    cost m r A B ≤ (m+1) * (A^2 + B^4 + (1/r)^4) := by
  have h₁ : 2 * (1/r) * A * B ≤ A^2 + B^4 + (1/r)^4 := by
    nlinarith [sq_nonneg (A - (1/r)*B),sq_nonneg (B^2 - (1/r)^2)]
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left h₁ hm,sq_nonneg (A-B^2),sq_nonneg ((1/r)^2)]

theorem cost_summable (hm : 0 ≤ m) (ha : ∀ n, 0 ≤ A n) (hb : ∀ n, 0 ≤ B n)
    (asq : Summable (fun n => (A n)^2)) (bq : Summable (fun n => (B n)^4)) :
    Summable (fun n => cost m (2^n) (A n) (B n)) := by
  have hg : Summable (fun n : ℕ => (1/(2:ℝ)^n)^4) := by
    simp_rw [one_div,← inv_pow,← pow_mul,Nat.mul_comm _ 4,pow_mul]
    exact summable_geometric_of_lt_one (r := ((2:ℝ)⁻¹)^4) (by norm_num) (by norm_num)
  exact Summable.of_nonneg_of_le (fun n => by
    have := ha n
    have := hb n
    unfold cost
    positivity) (fun n => cost_le hm (2^n) (A n) (B n)) (((asq.add bq).add hg).mul_left (m+1))

theorem sum_sq_add (ha : Summable (fun n => (A n)^2))
    (hb : Summable (fun n => (B n)^2)) :
    Summable (fun n => (A n + B n)^2) := by
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => show
    (A n + B n)^2 ≤ 2 * ((A n)^2 + (B n)^2) by nlinarith [sq_nonneg (A n-B n)])
      ((ha.add hb).mul_left 2)

end QINilpotent.PaperI.Mark

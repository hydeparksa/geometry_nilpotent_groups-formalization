module

public import QINilpotent.PaperI.AuditUniform.Approximation

/-! Choose successive meshes by squaring. A fixed number of extra derivatives pays for both the rank of the approximation and growth of the residual. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Metric

def radius (a : ℝ) (n : ℕ) := a^(2^n)
def budget (a : ℝ) (d n : ℕ) := radius a n ^ (d+1)
def extra (d : ℕ) := (d+1)*6

variable {a : ℝ} (ha : 2 ≤ a) (d n : ℕ)
include ha

theorem radius_min : a ≤ radius a n :=
  le_self_pow₀ (by linarith) (by positivity)

theorem radius_ge : (2:ℝ)^n ≤ radius a n :=
  (pow_le_pow_right₀ one_le_two (Nat.lt_two_pow_self (n := n)).le).trans
    (pow_le_pow_left₀ (by norm_num) ha _)

theorem radius_pos : 0 < radius a n :=
  lt_of_lt_of_le (by linarith : 0 < a) (radius_min ha _)

theorem budget_min : radius a n ≤ budget a d n :=
  le_self_pow₀ (one_le_two.trans (ha.trans (radius_min ha _))) (Nat.succ_ne_zero _)

theorem budget_pos : 0 < budget a d n := (radius_pos ha _).trans_le (budget_min ha _ _)

omit ha in
theorem budget_sq : budget a d (n+1) = budget a d n ^ 2 := by
  simp only [budget,radius,pow_succ (2:ℕ) n,pow_mul]
  simp only [← pow_mul]
  ring

theorem rank_bound {R D : ℝ} (r : ℕ) (hR : 0 < R) (hD : 0 ≤ D)
    (k : 1 + 2 * ((1+R)^d * D) ≤ a)
    (le : (r:ℝ) ≤ (((radius a n)⁻¹ + R) / (radius a n)⁻¹)^d * D) :
    1 + 2 * r ≤ budget a d n := by
  let x := radius a n
  have pos : 0 < x := radius_pos ha n
  have one : 1 ≤ x := one_le_two.trans (ha.trans (radius_min ha n))
  have b : (x⁻¹ + R)/x⁻¹ ≤ (1+R)*x := by
    rw [div_inv_eq_mul,add_mul,inv_mul_cancel₀ pos.ne',add_mul,one_mul]
    exact add_le_add_left one _
  calc
    _ ≤ 1 + 2 * (((x⁻¹+R)/x⁻¹)^d * D) := by gcongr
    _ ≤ x^d + 2 * (((1+R)*x)^d * D) := by
      exact add_le_add (one_le_pow₀ one) (by gcongr)
    _ = (1 + 2 * ((1+R)^d * D)) * x^d := by rw [mul_pow]; ring
    _ ≤ x * x^d := mul_le_mul_of_nonneg_right (k.trans (radius_min ha _)) (by positivity)
    _ = budget a d n := (pow_succ' x d).symm

theorem error_bound {D : ℝ} (hD : (2:ℝ)^extra d ≤ D) :
    budget a d (n+1) * ((radius a n)⁻¹ + (radius a n)⁻¹)^extra d ≤
      D / budget a d (n+1)^2 := by
  have h := budget_pos ha d n
  have eq : radius a n ^ extra d = budget a d n ^ 6 := pow_mul _ _ _
  rw [budget_sq,← two_mul,mul_pow,inv_pow,eq]
  calc
    _ = (2:ℝ)^extra d / (budget a d n ^ 2)^2 := by field_simp
    _ ≤ _ := by gcongr

theorem total_bound {D : ℝ} (hD : 0 ≤ D) (r : ℕ)
    (le : 1 + 2 * r ≤ budget a d n) :
    (1+2*r) * (D / budget a d n ^ 2) ≤ (1/2:ℝ)^n * D := by
  have h := budget_pos ha d n
  have z := (radius_ge ha n).trans (budget_min ha d n)
  calc
    _ ≤ budget a d n * (D / budget a d n ^ 2) := by gcongr
    _ = D / budget a d n := by field_simp
    _ ≤ D / (2:ℝ)^n := by gcongr
    _ = _ := by rw [div_pow,one_pow,one_div,mul_comm,div_eq_mul_inv]

end QINilpotent.PaperI.Estimates.Uniform

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The truncated logarithmic derivative. Squaring a unipotent operator has no small denominators beyond the constant term. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open Polynomial



noncomputable def defect (P : ℝ[X]) : ℝ[X] :=
  P.comp (X*(X+2)) * (X+2) - 2*P

theorem improve (P R : ℝ[X]) (k : ℕ) (h : defect P = X^k * R) (a : ℝ) :
    defect (P - X^k * C a) =
      X^k * (R - ((X+2)^(k+1)-2)*C a) := by
  rw [defect,sub_comp,mul_comp,pow_comp,X_comp,C_comp,mul_pow,pow_succ]
  unfold defect at h
  linear_combination h

theorem truncate (n : ℕ) :
    ∃ P : ℝ[X], P.eval 0 = 1 ∧ X^(n+1) ∣ defect P := by
  induction n with
  | zero =>
    refine ⟨1,by simp,1,?_⟩
    simp [defect]
  | succ n ih =>
    obtain ⟨P,b,R,h⟩ := ih
    let a := R.eval 0 / ((2:ℝ)^(n+1+1)-2)
    have u : (2:ℝ) < 2^(n+1+1) := by
      simpa using pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
        (show 1 < n+1+1 by omega)
    have v : (2:ℝ)^(n+1+1)-2 ≠ 0 := sub_ne_zero.mpr u.ne'
    refine ⟨P-X^(n+1)*C a,by simp [b],?_⟩
    rw [improve P R _ h,pow_succ X (n+1)]
    apply mul_dvd_mul_left
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [a,mul_div_cancel₀ _ v]

end QINilpotent.SmoothExp

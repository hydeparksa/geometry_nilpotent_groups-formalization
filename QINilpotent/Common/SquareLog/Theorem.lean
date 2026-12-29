module

public import QINilpotent.Common.SquareLog.Recursion

/-! A smooth operator factor with the required covariance under squaring. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open Polynomial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def coefficient (P : ℝ[X]) (A : E →L[ℝ] E) := aeval (A-1) P

theorem smooth_coefficient (P : ℝ[X]) :
    ContDiff ℝ ∞ (fun A : E →L[ℝ] E => coefficient P A) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    simp only [coefficient,map_add]
    exact a.add b
  | monomial n a =>
    simp only [coefficient,← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)

theorem coefficient_one (P : ℝ[X]) (h : P.eval 0 = 1) :
    coefficient P (1 : E →L[ℝ] E) = 1 := by
  rw [coefficient,sub_self,← coeff_zero_eq_aeval_zero',coeff_zero_eq_eval_zero,h,map_one]

theorem coefficient_square (P : ℝ[X]) {n : ℕ} (h : X^(n+1) ∣ defect P) (A : E →L[ℝ] E)
    (u : (A-1)^n = 0) :
    coefficient P (A*A) * (A+1) = (2:ℝ) • coefficient P A := by
  obtain ⟨R,b⟩ := h
  have e := congrArg (aeval (A-1)) b
  rw [defect,map_sub,map_mul,map_mul,map_mul,map_pow,aeval_X,pow_succ,u,zero_mul,zero_mul,
    aeval_comp,map_mul,aeval_X,map_add,aeval_X,map_ofNat] at e
  have v : (A-1) + 2 = A+1 := by rw [show (2 : E →L[ℝ] E) = 1+1 by norm_num]; abel
  have w : (A-1)*(A+1) = A*A-1 := by rw [sub_mul,mul_add,mul_one,one_mul]; abel
  rw [v,w,sub_eq_zero] at e
  rw [coefficient,coefficient,e,two_smul,two_mul]

end QINilpotent.SmoothExp

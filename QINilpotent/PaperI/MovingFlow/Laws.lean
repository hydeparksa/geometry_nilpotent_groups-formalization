module

public import QINilpotent.PaperI.MovingFlow.Time

/-! Polynomial continuation makes the interpolated powers a one-parameter group. If the time-one map respects a bilinear law then so do all the powers. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

variable {N : Module.End ℝ E} {m : ℕ} (hn : N^m = 0)
include hn

theorem path_add (s t : ℝ) (x : E) : path N m (s+t) x = path N m s (path N m t x) := by
  refine agree ((path_polynomial N m x).comp (PolynomialMap.identity.add (.const t)))
    (path_polynomial N m (path N m t x)) ?_ s
  intro n
  refine agree ((path_polynomial N m x).comp ((PolynomialMap.const (n:ℝ)).add .identity))
    ((path_polynomial N m x).map (path N m n)) ?_ t
  intro k
  simp only [← Nat.cast_add,path_nat hn,pow_add,mul_apply_eq_comp]

theorem path_law (β : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (h : ∀ x y, β ((1+N) x) ((1+N) y) = (1+N) (β x y))
    (x y : E) (t : ℝ) : β (path N m t x) (path N m t y) = path N m t (β x y) := by
  refine agree ((path_polynomial N m x).bilinear (path_polynomial N m y) β)
    (path_polynomial N m (β x y)) ?_ t
  intro k
  simp only [path_nat hn]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,h,ih]

omit hn in
theorem log_later (N : Module.End ℝ E) {n m : ℕ} (hn : N^n = 0) (le : n ≤ m) :
    logarithm N n = logarithm N m := by
  apply Finset.sum_subset (Finset.range_mono le)
  intro j _ hj
  rw [pow_eq_zero_of_le (not_lt.mp (mt Finset.mem_range.mpr hj)) hn,smul_zero]

omit hn in
theorem log_map {F : Type*} [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F)
    {D : Module.End ℝ F} (h : ∀ x, p (N x) = D (p x)) (m : ℕ) (x : E) :
    p (logarithm N m x) = logarithm D m (p x) := by
  have he (n : ℕ) : p ((N^n) x) = (D^n) (p x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih]
  simp only [logarithm,truncation,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,he]

end QINilpotent.PaperI.Moving.Newton

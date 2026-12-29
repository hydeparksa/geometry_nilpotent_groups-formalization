module

public import QINilpotent.PaperII.ShortDifference.Basic

/-! Cauchy estimates lower the growth order under differentiation. Entire functions with polynomial growth have vanishing high differences. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex
variable {f g : ℂ → ℂ} {n m : ℕ} {u z : ℂ}

def Growth (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖)^n

theorem Growth.translate (h : Growth n f) (u : ℂ) : Growth n (fun z => f (z+u)) := by
  obtain ⟨C,c,b⟩ := h
  refine ⟨C * (1 + ‖u‖)^n,by positivity,fun z => (b _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_add_le z u,mul_nonneg (norm_nonneg u) (norm_nonneg z)]) _) c

theorem Growth.sub (h : Growth n f) (k : Growth n g) : Growth n (fun z => f z - g z) := by
  obtain ⟨C,c,b⟩ := h
  obtain ⟨D,d,t⟩ := k
  refine ⟨C+D,add_nonneg c d,fun z => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (b _) (t _)

theorem Growth.steps (h : Growth n f) (u : ℂ) (k : ℕ) : Growth n (step u k f) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [step];exact (ih.translate u).sub ih

theorem Growth.derivative (h : Growth (n+1) f) (d : Differentiable ℂ f) :
    Growth n (deriv f) := by
  obtain ⟨C,c,b⟩ := h
  refine ⟨C * 2^(n+1),by positivity,fun z => ?_⟩
  have a : 0 < 1 + ‖z‖ := by positivity
  have q : ∀ w ∈ sphere z (1 + ‖z‖), ‖f w‖ ≤ C * (2 * (1 + ‖z‖))^(n+1) := by
    intro w t
    rw [mem_sphere] at t
    have r := dist_triangle w z 0
    rw [dist_zero_right,dist_zero_right] at r
    exact (b _).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) c
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le a d.diffContOnCl q).trans
  rw [div_le_iff₀ a,mul_pow,pow_succ (1+‖z‖)]
  exact le_of_eq (by ring)

theorem step_deriv (d : Differentiable ℂ f) (u : ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (step u k f) (step u k (deriv f) z) z := by
  induction k generalizing z with
  | zero => exact (d z).hasDerivAt
  | succ k ih =>
    have t := (ih (z+u)).comp z ((hasDerivAt_id' z).add_const u)
    rw [mul_one] at t
    rw [step_succ,step]
    exact t.sub (ih _)

theorem Growth.entire (h : Growth n f) (d : Differentiable ℂ f) (u z : ℂ) :
    step u (n+1) f z = 0 := by
  induction n generalizing f z with
  | zero =>
    obtain ⟨C,_,b⟩ := h
    have t : Bornology.IsBounded (range f) := isBounded_iff_forall_norm_le.mpr
      ⟨C,by rintro _ ⟨x,rfl⟩;simpa using b x⟩
    rw [step_succ,step_zero,d.apply_eq_apply_of_bounded t (z+u) z,sub_self]
  | succ n ih =>
    have t (w : ℂ) : HasDerivAt (step u (n+1) f) 0 w :=
      (ih (h.derivative d) d.deriv w) ▸ step_deriv d u (n+1) w
    rw [step_succ,sub_eq_zero]
    exact is_const_of_deriv_eq_zero (fun w => (t w).differentiableAt) (fun w => (t w).deriv) _ _

end QINilpotent.PaperII.Short

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Module

/-! Elementary primitives for the first three weights in exponential
coordinates. The range can be any real normed vector space. -/
@[expose] public section
namespace QINilpotent
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℝ → M} {a b c : M}

theorem primitive_quadratic (hf : ∀ t : ℝ, HasDerivAt f (a + t • b + t^2 • c) t)
    (t : ℝ) : f t = f 0 + t • a + (t^2/2) • b + (t^3/3) • c := by
  let g := fun s : ℝ => f 0 + s • a + (s^2/2) • b + (s^3/3) • c
  have hd (s : ℝ) : HasDerivAt g (a + s • b + s^2 • c) s := by
    have d := ((((hasDerivAt_id' s).smul_const a).const_add (f 0)).fun_add
      (((hasDerivAt_pow 2 s).div_const 2).smul_const b)).fun_add
      (((hasDerivAt_pow 3 s).div_const 3).smul_const c)
    norm_num at d
    exact d
  have zero (s : ℝ) : HasDerivAt (fun r => f r - g r) 0 s := by
    simpa only [sub_self] using (hf s).fun_sub (hd s)
  have eq := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  have unit : g 0 = f 0 := by simp [g]
  rw [unit,sub_self] at eq
  exact sub_eq_zero.mp eq

theorem primitive_linear (hf : ∀ t : ℝ, HasDerivAt f (a + t • b) t)
    (t : ℝ) : f t = f 0 + t • a + (t^2/2) • b := by
  have h (s : ℝ) : HasDerivAt f (a + s • b + s^2 • (0 : M)) s := by simp [hf s]
  simpa only [smul_zero,add_zero] using primitive_quadratic h t

theorem primitive_constant (hf : ∀ t : ℝ, HasDerivAt f a t) (t : ℝ) :
    f t = f 0 + t • a := by
  have h (s : ℝ) : HasDerivAt f (a + s • (0 : M)) s := by simp [hf s]
  simpa only [smul_zero,add_zero] using primitive_linear h t

end QINilpotent

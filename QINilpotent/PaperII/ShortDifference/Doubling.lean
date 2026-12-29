module

public import QINilpotent.PaperII.ShortDifference.Growth

/-! Doubling a step in the last nonzero difference multiplies it by a power of two. Polynomial growth therefore bounds the order independently of how high the first vanishing difference was. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex
variable {f g : ℂ → ℂ} {n m : ℕ} {u z : ℂ}

theorem step_first (u : ℂ) (n : ℕ) (f : ℂ → ℂ) :
    step u n (step u 1 f) = step u (n+1) f := by rw [← step_add,Nat.add_comm]

theorem step_plus (u : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    step u n (fun t => f t + g t) z = step u n f z + step u n g z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [step_succ,ih,ih,step_succ,step_succ]; abel

theorem step_double (h : ∀ z, step u (m+1) f z = 0) (z : ℂ) :
    step (2*u) m f z = 2^m * step u m f z := by
  induction m generalizing f z with
  | zero => simp [step_zero]
  | succ m ih =>
    have t : step (2*u) 1 f = fun w => step u 1 f (u+w) + step u 1 f w := by
      funext w
      simp only [step_succ,step_zero,two_mul,add_comm u w,add_assoc]
      abel
    have d := ih (f := step u 1 f) (by rw [step_first];exact h)
    have q := h z
    rw [step_succ,add_comm z u,sub_eq_zero] at q
    rw [← step_first (2*u),t,step_plus,step_translate,d,d,step_first,q,pow_succ]
    ring

theorem step_pow (h : ∀ u z, step u (m+1) f z = 0) (z u : ℂ) (k : ℕ) :
    step (2^k*u) m f z = (2^k)^m * step u m f z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,step_double (h _),ih,mul_pow,← mul_assoc]

theorem Growth.variable_step (h : Growth n f) (m : ℕ) (z a : ℂ) :
    Growth n (fun w => step w m f (z+a*w)) := by
  induction m generalizing a with
  | zero =>
    obtain ⟨C,c,b⟩ := h.translate z
    refine ⟨C * (1+‖a‖)^n,by positivity,fun w => ?_⟩
    dsimp only
    rw [step_zero,add_comm z,mul_assoc,← mul_pow]
    refine (b (a*w)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) c)
    rw [norm_mul]
    nlinarith [norm_nonneg w,norm_nonneg a]
  | succ m ih =>
    simpa only [step_succ,add_mul,one_mul,add_assoc] using (ih (a+1)).sub (ih a)

theorem Growth.descend (h : Growth n f) (g : ∀ u z, step u (m+1) f z = 0)
    (l : n < m) (u z : ℂ) : step u m f z = 0 := by
  obtain ⟨C,c,b⟩ := h.variable_step m z 0
  by_contra v
  obtain ⟨k,w⟩ := pow_unbounded_of_one_lt (C * (1+‖u‖)^n / ‖step u m f z‖)
    (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (norm_pos_iff.mpr v)] at w
  have a : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have p := b (2^k * u)
  dsimp only at p
  rw [zero_mul,add_zero,step_pow g] at p
  simp only [norm_mul,norm_pow,Complex.norm_two] at p
  have q : 1 + (2:ℝ)^k * ‖u‖ ≤ 2^k * (1+‖u‖) := by linarith
  apply (not_lt.mpr p)
  calc
    _ ≤ C * ((2:ℝ)^k * (1+‖u‖))^n := by gcongr
    _ = (2^k)^n * (C * (1+‖u‖)^n) := by rw [mul_pow];ring
    _ < (2^k)^(n+1) * ‖step u m f z‖ := by rw [pow_succ,mul_assoc];gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a l) (norm_nonneg _)

end QINilpotent.PaperII.Short

module

public import Mathlib.Analysis.Complex.Liouville

/-! Finite differences on a commuting plane. A difference of order n only tests a finite string of n+1 points. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex
variable {f g : ℂ → ℂ} {n m : ℕ} {u z : ℂ}

noncomputable def step (u : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n+1, f => fun z => step u n f (z+u) - step u n f z

theorem step_zero (u : ℂ) (f : ℂ → ℂ) : step u 0 f = f := rfl
theorem step_succ (u : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    step u (n+1) f z = step u n f (z+u) - step u n f z := by rw [step]

theorem step_add (u : ℂ) (n m : ℕ) (f : ℂ → ℂ) :
    step u (n+m) f = step u m (step u n f) := by
  induction m with
  | zero => rfl
  | succ m ih => funext z;rw [← Nat.add_assoc,step_succ,ih,step_succ]

theorem step_translate (u v : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    step u n (fun t => f (v+t)) z = step u n f (v+z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [step_succ,ih,ih,← add_assoc,step_succ]

theorem step_sub (u : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    step u n (fun t => f t - g t) z = step u n f z - step u n g z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [step_succ,ih,ih,step_succ,step_succ]; abel

theorem step_const_mul (u : ℂ) (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    step u n (fun t => c * f t) z = c * step u n f z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [step_succ,ih,ih,step_succ,mul_sub]

theorem step_congr (h : ∀ k : ℕ, k ≤ n → f (z + k • u) = g (z + k • u)) :
    step u n f z = step u n g z := by
  induction n generalizing z with
  | zero => simpa [step] using h 0 le_rfl
  | succ n ih =>
    rw [step_succ,step_succ,ih (z := z) (fun k a => h k a.step),
      ih (z := z+u) (fun k a => ?_)]
    simpa only [succ_nsmul,add_assoc,add_comm u] using h (k+1) (Nat.succ_le_succ a)

theorem step_vanish (h : ∀ k : ℕ, k ≤ n → f (z + k • u) = 0) : step u n f z = 0 := by
  rw [step_congr (g := fun _ => 0) h]
  clear h
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [step_succ,ih,ih,sub_zero]

theorem step_head (h : ∀ k : ℕ, 0 < k → k ≤ n → f (z + k • u) = 0)
    (b : step u n f z = 0) : f z = 0 := by
  induction n with
  | zero => exact b
  | succ n ih =>
    have w : step u n f (z+u) = 0 := by
      apply step_vanish
      intro k a
      simpa only [succ_nsmul,add_assoc,add_comm u] using h (k+1) k.succ_pos (Nat.succ_le_succ a)
    rw [step_succ,w,zero_sub,neg_eq_zero] at b
    exact ih (fun k a t => h k a t.step) b

end QINilpotent.PaperII.Short

module

public import QINilpotent.PaperI.MovingFlow.Polynomial
public import QINilpotent.PaperI.MovingPrefix.Average

/-! Newton interpolation gives polynomial powers of a unipotent operator. The logarithm is their velocity at zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

variable (N : Module.End ℝ E) (m : ℕ)

noncomputable def binomial (t : ℝ) (i : ℕ) :=
  (i.factorial : ℝ)⁻¹ * (descPochhammer ℝ i).eval t

noncomputable def coefficients (i : ℕ) :=
  (i.factorial : ℝ)⁻¹ * (derivative (descPochhammer ℝ i)).eval 0

noncomputable def path (t : ℝ) := truncation N (binomial t) m

noncomputable def logarithm := truncation N coefficients m

theorem binomial_nat (n i : ℕ) : binomial n i = n.choose i := by
  rw [binomial,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero i)]

theorem path_polynomial (x : E) : PolynomialMap (fun t => path N m t x) := by
  simp only [path,truncation,LinearMap.sum_apply,LinearMap.smul_apply]
  apply PolynomialMap.sum
  intro i _
  exact ((PolynomialMap.const (i.factorial : ℝ)⁻¹).smul (poly_eval (descPochhammer ℝ i))).smul
    (.const _)

variable {N m} (hn : N^m = 0)
include hn

theorem path_nat (n : ℕ) : path N m n = (1+N)^n := by
  rw [path,truncation,add_comm,(Commute.one_right N).add_pow]
  simp only [binomial_nat,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_comm _ (N^_),
    one_pow,mul_one]
  rcases le_total m (n+1) with le|le
  · apply Finset.sum_subset (Finset.range_mono le)
    intro i _ hi
    rw [pow_eq_zero_of_le (not_lt.mp (mt Finset.mem_range.mpr hi)) hn,zero_mul]
  · symm
    apply Finset.sum_subset (Finset.range_mono le)
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (not_lt.mp (mt Finset.mem_range.mpr hi)),Nat.cast_zero,mul_zero]

theorem path_zero : path N m 0 = 1 := by simpa using path_nat hn 0

theorem path_one : path N m 1 = 1+N := by simpa using path_nat hn 1

end QINilpotent.PaperI.Moving.Newton

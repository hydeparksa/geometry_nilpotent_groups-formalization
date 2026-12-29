module

public import QINilpotent.PaperII.Two.Exponents

/-! Two affine bounds on the product of the absolute horizontal
scales. The upper bound is Bernoulli's inequality. For the lower bound,
interpolate the k-th power between the first and d-th powers. -/
@[expose] public section
namespace QINilpotent.PaperII.Two
open Module Set Bigrading Character
open scoped ContDiff

variable {r : Exponents} {z s t ε f δ M : ℝ} {m n k d : ℕ}

theorem power_gap (hz : 0 ≤ z) (hd : 2 ≤ d) :
    (z-1)^2 ≤ z^d - 1 - d*(z-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2+n = n+1+1 by omega,pow_succ z (n+1)]
  have h := mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (by linarith : -1 ≤ z) (n+1)) hz
  push_cast at *
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (z-1))]

private theorem rise (hz : 0 ≤ z) (n : ℕ) :
    z^n - 1 ≤ n*z^n*(z-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : 0 ≤ (z^(n+1)-1)*(z-1) := by
      rcases le_total z 1 with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hz h)) (by linarith)
      exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) (by linarith)
    rw [pow_succ] at t ⊢
    push_cast
    linarith [mul_le_mul_of_nonneg_right ih hz]

theorem interpolate (hz : 0 ≤ z) (hk : 0 < k) (hd : k < d) :
    ((d:ℝ)-1)*z^k - (k-1:ℝ)*z^d ≤ ((d:ℝ)-k)*z := by
  have a : z^k-z ≤ (k-1:ℝ)*z^k*(z-1) := by
    have e := mul_le_mul_of_nonneg_right (rise hz (k-1)) hz
    rw [Nat.cast_sub hk,Nat.cast_one,sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel hk] at e
    refine e.trans_eq ?_
    have f : z^(k-1)*z = z^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [← f]
    ring
  have b : (d-k:ℝ)*z^k*(z-1) ≤ z^d-z^k := by
    have e := one_add_mul_sub_le_pow (by linarith : -1 ≤ z) (d-k)
    rw [Nat.cast_sub hd.le] at e
    have t := mul_le_mul_of_nonneg_right e (pow_nonneg hz k)
    rw [← pow_add,Nat.sub_add_cancel hd.le] at t
    linarith
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have dk : (k:ℝ) ≤ d := by exact_mod_cast hd.le
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr dk),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr k1)]

namespace Exponents

noncomputable def upper (r : Exponents) (D : ℝ) := 1 + (D-1)/r.d

noncomputable def lower (r : Exponents) (D f : ℝ) :=
  (((r.d:ℝ)-1)*f - ((r.k:ℝ)-1)*D)/(r.d-r.k:ℝ)

theorem two (r : Exponents) : (2:ℝ) ≤ r.d := by
  exact_mod_cast (show 2 ≤ r.d from Nat.succ_le_of_lt (lt_of_le_of_lt r.pos r.lt))

theorem above (r : Exponents) (hz : 0 ≤ z) : z ≤ r.upper (z^r.d) := by
  rw [upper,← sub_le_iff_le_add',le_div_iff₀ (by linarith [r.two] : 0 < (r.d:ℝ))]
  linarith [one_add_mul_sub_le_pow (by linarith : -1 ≤ z) r.d]

theorem below (hf : f ≤ z^r.k) (hz : 0 ≤ z) : r.lower (z^r.d) f ≤ z := by
  have h : (r.k:ℝ) < r.d := by exact_mod_cast r.lt
  rw [lower,div_le_iff₀ (by linarith : 0 < (r.d-r.k:ℝ))]
  linarith [interpolate hz r.pos r.lt,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ (r.d:ℝ)-1 by linarith [r.two])]

end Exponents

namespace Exponents

theorem sign_gap (r : Exponents) (hz : 0 ≤ z) (hf : f ≤ 0) :
    r.lower (z^r.d) f ≤ 0 ∧ 1/2 ≤ r.upper (z^r.d) := by
  have h : (r.k:ℝ) < r.d := by exact_mod_cast r.lt
  have k : (1:ℝ) ≤ r.k := by exact_mod_cast r.pos
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos_of_le (le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (r.d:ℝ)-1) hf)
        (mul_nonneg (by linarith) (pow_nonneg hz _)))) (by linarith)
  rw [upper,← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < (r.d:ℝ))]
  linarith [r.two,pow_nonneg hz r.d]

theorem lower_one (r : Exponents) : r.lower 1 1 = 1 := by
  have h : (r.k:ℝ) < r.d := by exact_mod_cast r.lt
  rw [lower,div_eq_iff (by linarith : (r.d-r.k:ℝ) ≠ 0)]
  ring

theorem upper_one (r : Exponents) : r.upper 1 = 1 := by simp [upper]

end Exponents

end QINilpotent.PaperII.Two

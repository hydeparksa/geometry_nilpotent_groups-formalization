module

public import QINilpotent.PaperI.BoxPolynomial.Split

/-! A polynomial remainder multiplied by the square of the radius cannot obey the subquadratic estimate on the geometric sequence unless it vanishes. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure



theorem radial_zero {a K : ℝ} {q : Polynomial ℝ}
    (h : ∀ j : ℕ, ‖8^j*a + (8^j)^2*q.eval (8^j)‖ ≤ K*32^j) : q = 0 := by
  have est (j : ℕ) : ‖q.eval (8^j)‖ ≤ (K+‖a‖) * (1/2)^j := by
    have le := norm_sub_le (8^j*a + (8^j)^2*q.eval (8^j)) (8^j*a)
    rw [add_sub_cancel_left,norm_mul,Real.norm_of_nonneg (by positivity)] at le
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < ((8:ℝ)^j)^2)]
    refine le.trans ((add_le_add (h j) (show ‖8^j*a‖ ≤ ‖a‖ * (32:ℝ)^j from ?_)).trans_eq ?_)
    · rw [norm_mul,Real.norm_of_nonneg (by positivity),mul_comm ‖a‖]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
        (norm_nonneg _)
    · rw [← add_mul,← pow_mul,mul_comm j,pow_mul,mul_left_comm,← mul_pow]
      norm_num
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (K+‖a‖)
  rw [mul_zero] at small
  have lim := squeeze_zero (fun _ => norm_nonneg _) est small
  rcases le_or_gt q.degree 0 with le|gt
  · have eq := Polynomial.eq_C_of_degree_le_zero le
    rw [eq] at lim
    simp only [Polynomial.eval_C] at lim
    have z := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim)
    rw [eq,z,map_zero]
  · have large := q.tendsto_norm_atTop gt (tendsto_norm_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)))
    exact (not_tendsto_nhds_of_tendsto_atTop large 0 lim).elim

end QINilpotent.PaperI.Geometry

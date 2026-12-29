module

public import QINilpotent.PaperI.FreeDrift.Polynomial

/-! A polynomial map from a finite-dimensional space has polynomial
growth. For drift substitutions one bound covers both directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

theorem polynomial_growth {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : E → M} (h : PolynomialMap f) :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)^d := by
  induction h with
  | const v =>
    refine ⟨‖v‖ + 1,0,by positivity,fun x => ?_⟩
    rw [pow_zero,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  | add _ _ p q =>
    obtain ⟨C,d,hC,a⟩ := p
    obtain ⟨D,e,hD,b⟩ := q
    refine ⟨C+D,max d e,by positivity,fun x => ?_⟩
    have hx : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hC.le))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hD.le)))
  | factor l _ p =>
    obtain ⟨C,d,hC,a⟩ := p
    let B := ‖l.toContinuousLinearMap‖ + 1
    have hb : 0 < B := by unfold B; positivity
    refine ⟨B*C,d+1,by positivity,fun x => ?_⟩
    have hl : ‖l x‖ ≤ B * (1+‖x‖) :=
      (l.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left zero_le_one)
          (norm_nonneg _) hb.le)
    rw [norm_smul,pow_succ]
    exact (mul_le_mul hl (a x) (norm_nonneg _) (by positivity)).trans_eq (by ring)

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)

theorem bound :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ w, ‖D.linear F w‖ ≤ C * (1 + ‖w‖)^d :=
  polynomial_growth (D.polynomial F)

theorem bound_both :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ w, ‖D.linear F w‖ ≤ C * (1 + ‖w‖)^d ∧
      ‖D.linear F (-w)‖ ≤ C * (1 + ‖w‖)^d := by
  obtain ⟨C,d,hC,b⟩ := D.bound F
  exact ⟨C,d,hC,fun w => ⟨b w,by simpa only [norm_neg] using b (-w)⟩⟩

end Drift

end QINilpotent.PaperI.Geometry.Free

module

public import QINilpotent.PaperII.Paths.Uniform

/-! The contact equation in two forms. For the higher-order
displacement the coefficient of the horizontal error vanishes at
the origin. This is the cancellation used for red:zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    {B : G ≃ G} {K J : ℝ≥0} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]

open Stratified

theorem sq_add {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) _).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem sq_sub {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  simpa only [sub_eq_add_neg,norm_neg] using sq_add x (-y)

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
include H in
theorem contact_bounds (R a S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : L) (v : V) (T : V →L[ℝ] V),
      ‖k‖ ≤ R → ‖v‖ ≤ a → ‖T‖ ≤ S →
      ‖contactValue e (i v) k (i (T v))‖^2 ≤ C * (‖k‖^2 + ‖T‖^2) ∧
      ‖contactValue e (i v) k (i (T v)) - i (T v)‖^2 ≤ C * ‖k‖^2 := by
  obtain ⟨P,hP,h⟩ := psi_bound H R
  let I := i.toContinuousLinearMap
  let A := ‖e.ad‖ * (‖I‖ * a)
  let B := P * (‖I‖ * a)
  let J := B * S
  refine ⟨2 * (A^2 + B^2 + J^2),by positivity,fun k v T hk hv ht => ?_⟩
  have iv : ‖i v‖ ≤ ‖I‖ * a := (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have tv : ‖i (T v)‖ ≤ ‖I‖ * (‖T‖ * a) := (I.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _))
  have ad : ‖e.ad k (i v)‖ ≤ A * ‖k‖ := by
    refine ((e.ad k).le_opNorm _).trans ?_
    have a₀ := (norm_nonneg _).trans hv
    unfold A
    rw [mul_right_comm _ _ ‖k‖]
    exact mul_le_mul (e.ad.le_opNorm k) iv (norm_nonneg _) (by positivity)
  have w : ‖e.psi k (i (T v))‖ ≤ B * ‖T‖ := by
    refine ((e.psi k).le_opNorm _).trans ((mul_le_mul (h k hk).1 tv
      (norm_nonneg _) hP).trans_eq ?_)
    unfold B
    ring
  have err : ‖e.psi k (i (T v)) - i (T v)‖ ≤ J * ‖k‖ := by
    refine ((e.psi k - ContinuousLinearMap.id ℝ L).le_opNorm (i (T v))).trans ?_
    have a₀ := (norm_nonneg _).trans hv
    have j : ‖i (T v)‖ ≤ ‖I‖ * (S * a) :=
      tv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht a₀) (norm_nonneg _))
    exact (mul_le_mul (h k hk).2 j (norm_nonneg _) (by positivity)).trans_eq (by unfold J B; ring)
  have sm (x y : L) (a b : ℝ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x+y‖^2 ≤ 2 * (a^2 + b^2) :=
    (sq_add x y).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_le_pow_left₀ (norm_nonneg _) hy _))
      (by norm_num))
  constructor
  · refine (sm _ _ _ _ ad w).trans ?_
    rw [mul_pow,mul_pow]
    nlinarith [sq_nonneg (A*‖T‖),sq_nonneg (B*‖k‖),sq_nonneg (J*‖T‖),sq_nonneg (J*‖k‖)]
  · rw [contactValue,add_sub_assoc]
    refine (sm _ _ _ _ ad err).trans ?_
    rw [mul_pow,mul_pow]
    nlinarith [sq_nonneg (B*‖k‖)]

end QINilpotent.PaperII.Energy

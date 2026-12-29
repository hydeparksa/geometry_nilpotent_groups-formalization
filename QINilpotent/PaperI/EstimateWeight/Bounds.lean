module

public import QINilpotent.PaperI.EstimateWeight.Basic

/-! Control of the dilation norms along a geometric progression. Positivity
of all weights gives at least first-order contraction. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
namespace GradedScale
variable (A : GradedScale e)

theorem power_bound {q B : ℝ} (hb : 1 ≤ B) (h : ‖A.act q‖ ≤ B) (j : ℕ) :
    ‖A.act (q^j)‖ ≤ B^j := by
  apply (A.act (q^j)).opNorm_le_bound (pow_nonneg (zero_le_one.trans hb) _)
  intro x
  induction j with
  | zero => simp [A.one]
  | succ j ih =>
    rw [pow_succ',A.mul,pow_succ',mul_assoc]
    exact ((A.act q).le_opNorm _).trans (mul_le_mul h ih (norm_nonneg _) (zero_le_one.trans hb))

theorem contraction [FiniteDimensional ℝ L] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖A.act t‖ ≤ C * t := by
  let c (j : Fin (finrank ℝ L)) :=
    ‖(A.basis.coord j).toContinuousLinearMap‖ * ‖A.basis j‖
  refine ⟨max 1 (∑ j, c j),le_max_left _ _,fun t ht ht' =>
    (A.act t).opNorm_le_bound (by positivity) (fun x => ?_)⟩
  rw [A.expansion]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht) (norm_nonneg x))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg ht _)]
  have he : t ^ A.weight j ≤ t := by
    simpa using pow_le_pow_of_le_one ht ht' (A.positive j)
  calc
    _ ≤ ‖(A.basis.coord j).toContinuousLinearMap‖ * ‖x‖ * (t * ‖A.basis j‖) := by
      exact mul_le_mul ((A.basis.coord j).toContinuousLinearMap.le_opNorm x)
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity) (by positivity)
    _ = c j * t * ‖x‖ := by unfold c; ring

theorem lower [FiniteDimensional ℝ L] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x, R * ‖x‖ ≤ C * ‖A.act R x‖ := by
  obtain ⟨C,hC,h⟩ := A.contraction
  refine ⟨C,hC,fun R hR x => ?_⟩
  have hr := zero_lt_one.trans_le hR
  have le := ((A.act R⁻¹).le_opNorm (A.act R x)).trans
    (mul_le_mul_of_nonneg_right (h R⁻¹ (by positivity) (inv_le_one_of_one_le₀ hR)) (norm_nonneg _))
  rw [A.cancel hr.ne'] at le
  exact (mul_le_mul_of_nonneg_left le hr.le).trans (le_of_eq (by field_simp))

end GradedScale

end QINilpotent.PaperI.Estimates

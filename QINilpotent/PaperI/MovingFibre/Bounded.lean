module

public import QINilpotent.PaperI.MovingFibre.Erase

/-! The dilation by t costs at most t to the class. Contract the erased letter by the reciprocal of that cost first. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n) (b : Basis ι ℝ V) (j : ι)

theorem scale_norm :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : W.L,
      ‖W.D.linear W.e t x‖ ≤ B * t^n * ‖x‖ := by
  let a := fun k => ‖(W.H.layer k).toContinuousLinearMap‖
  refine ⟨∑ k ∈ Finset.range n, a k, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun t ht x => ?_⟩
  have hp := zero_lt_one.trans_le ht
  rw [← W.H.sum_layers (W.D.linear W.e t x),Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [W.H.layer_scale k hp,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm (a k),mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ ht (Finset.mem_range.mp hk))
    ((W.H.layer k).toContinuousLinearMap.le_opNorm x) (norm_nonneg _) (by positivity)

theorem contract_norm :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∀ y : W.G, retract W b j 0 y = 1 →
      ‖W.e.exp.symm (W.D.δ t (retract W b j ((t^n)⁻¹) y))‖ ≤ B * ‖W.e.exp.symm y‖ := by
  obtain ⟨A,hA,h⟩ := scale_norm W
  have p := (chartAxis_poly W b j).smooth.of_le (m := 1) (by simp)
  obtain ⟨L,lip⟩ := p.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  refine ⟨A * L,by positivity,fun t ht y hy => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have hn : 0 < t^n := by positivity
  have z : chartAxis W b j 0 (W.e.exp.symm y) = 0 := by
    rw [← log_retract,hy,← W.e.zero,W.e.exp.symm_apply_apply]
  have hl := lip.dist_le_mul (t^n)⁻¹
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ ht)⟩ 0 ⟨le_rfl,zero_le_one⟩
  rw [dist_zero_right,Real.norm_of_nonneg (by positivity),dist_eq_norm] at hl
  have hb := ((chartAxis W b j (t^n)⁻¹ - chartAxis W b j 0).le_opNorm
    (W.e.exp.symm y)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  change ‖chartAxis W b j (t^n)⁻¹ (W.e.exp.symm y) - chartAxis W b j 0 (W.e.exp.symm y)‖ ≤ _ at hb
  rw [z,sub_zero] at hb
  rw [Stratified.log_scale hp,log_retract]
  refine (h t ht _).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  field_simp

theorem contract_compact {K : Set W.G} (hK : IsCompact K) :
    ∃ A : Set W.G, IsCompact A ∧ ∀ t : ℝ, 1 ≤ t → ∀ y ∈ K,
      retract W b j 0 y = 1 → W.D.δ t (retract W b j (t^n)⁻¹ y) ∈ A := by
  obtain ⟨B,hB,h⟩ := contract_norm W b j
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn W.e.exp.symm.continuous.continuousOn
  refine ⟨_,(isCompact_closedBall (0 : W.L) (B*C)).image W.e.exp.continuous,
    fun t ht y hy hz => ⟨_,?_,W.e.exp.apply_symm_apply _⟩⟩
  rw [mem_closedBall,dist_zero_right]
  exact (h t ht y hz).trans (mul_le_mul_of_nonneg_left (hC y hy) hB)

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperII.Cartan.Remainder

/-! The linearisation of every test sees exactly the diagonal
blocks. The zero contribution of an inner derivation follows at once. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P) {r : ℝ}

include H

theorem dilation_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ‖D.linear e r‖ ≤ C*r := by
  let a := fun j => ‖(H.layer j).toContinuousLinearMap‖
  refine ⟨∑ j ∈ Finset.range c, a j,Finset.sum_nonneg fun j _ => norm_nonneg _,fun r hr hr' =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Finset.sum_nonneg fun j _ =>
      norm_nonneg _) hr.le) ?_⟩
  intro x
  rw [← H.sum_layers (D.linear e r x),Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [H.layer_scale j hr,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm (a j),mul_assoc]
  exact mul_le_mul (pow_le_of_le_one hr.le hr' (by omega))
    ((H.layer j).toContinuousLinearMap.le_opNorm x) (norm_nonneg _) hr.le

include hp

theorem HomologyTest.off_diagonal (A : L →L[ℝ] L)
    (diag : ∀ j x, x ∈ stratum e i j → H.layer j (A x) = 0) :
    fderiv ℝ P (ContinuousLinearMap.id ℝ L) A = 0 := by
  let a := fderiv ℝ P (ContinuousLinearMap.id ℝ L)
  let B (j k : ℕ) := (H.layer k).toContinuousLinearMap.comp (A.comp (H.layer j).toContinuousLinearMap)
  have he (j k : ℕ) (x : L) : B j k x = H.layer k (A (H.layer j x)) := rfl
  have dec : A = ∑ j ∈ Finset.range c, ∑ k ∈ Finset.range c, B j k := by
    ext x
    change A x = ContinuousLinearMap.apply ℝ L x _
    simp only [map_sum,ContinuousLinearMap.apply_apply,he,H.sum_layers]
    rw [← map_sum,H.sum_layers]
  have zero (j k : ℕ) : a (B j k) = 0 := by
    by_cases h : j = k
    · subst k
      have z : B j j = 0 := ContinuousLinearMap.ext fun x => diag _ _ (H.layer_mem j x)
      rw [z,map_zero]
    have rel := hp.derivative (by norm_num : (0 : ℝ) < 2)
      (A := ContinuousLinearMap.id ℝ L) (B := ContinuousLinearMap.id ℝ L) (fun _ => rfl)
      (M := ((2 : ℝ)^(k+1)) • B j k) (N := ((2 : ℝ)^(j+1)) • B j k) (fun x => by
        simp only [smul_apply,map_smul,he,H.weight (H.layer_mem _ _) (by norm_num : (0 : ℝ) < 2),
          H.layer_scale j (by norm_num : (0 : ℝ) < 2)]
        exact smul_comm _ _ _)
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at rel
    by_contra hn
    exact h (Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
      (mul_right_cancel₀ hn rel.symm)))
  change a A = 0
  rw [dec]
  simp only [map_sum,zero,Finset.sum_const_zero]

theorem HomologyTest.inner (k : L) :
    fderiv ℝ P (ContinuousLinearMap.id ℝ L) (e.ad k) = 0 := by
  apply hp.off_diagonal H
  intro j x hx
  induction k using H.layer_induction with
  | mem l k hk => exact H.layer_zero (by omega : l+j+1 ≠ j) (H.ad_mem hk hx)
  | zero => simp
  | add y z a b => simp only [map_add,add_apply,a,b,add_zero]

end QINilpotent.PaperII.Cartan

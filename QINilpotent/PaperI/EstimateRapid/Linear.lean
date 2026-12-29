module

public import QINilpotent.PaperI.EstimateRapid.Basic

/-! Derivative estimates for affine changes of variables. In applications the
norms of a substitution and of its inverse are polynomial in the drift. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jet_linear {g : E → W} (hg : ContDiff ℝ ∞ g) (f : F →L[ℝ] E) (x : F) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t => g (f t)) x‖ ≤ ‖iteratedFDeriv ℝ n g (f x)‖ * ‖f‖^n := by
  change ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ _
  rw [f.iteratedFDeriv_comp_right hg x (by simp)]
  simpa using (iteratedFDeriv ℝ n g (f x)).norm_compContinuousLinearMap_le (fun _ => f)

theorem jet_affine {g : E → W} (hg : ContDiff ℝ ∞ g) (f : F →L[ℝ] E) (a : E) (x : F) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t => g (a + f t)) x‖ ≤
      ‖iteratedFDeriv ℝ n g (a + f x)‖ * ‖f‖^n := by
  have sm : ContDiff ℝ ∞ (fun t => g (a+t)) := hg.comp (contDiff_const.add contDiff_id)
  simpa only [iteratedFDeriv_comp_add_left] using jet_linear sm f x n

theorem jet_smul {g : E → W} (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t => r • g t) x‖ = |r| * ‖iteratedFDeriv ℝ n g x‖ := by
  change ‖iteratedFDeriv ℝ n (r • g) x‖ = _
  rw [iteratedFDeriv_const_smul_apply (hg.of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs]

theorem Rapid.smul {f : I → E → F} (h : Rapid z f) {r : I → ℝ}
    (hr : ∃ d : ℕ, ∀ i, |r i| ≤ (2+|z i|)^d) :
    Rapid z (fun i x => r i • f i x) := by
  obtain ⟨b,hb⟩ := hr
  refine ⟨fun i => contDiff_const.smul (h.smooth i),fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k n
  refine ⟨b+d,fun i j hj x => ?_⟩
  rw [jet_smul (h.smooth i),pow_add,mul_left_comm]
  exact mul_le_mul (hb i) (hd i j hj x) (by positivity) (by positivity)

theorem Rapid.linear {f : I → E → F} (h : Rapid z f) {g : I → W ≃L[ℝ] E}
    (hg : ∃ d : ℕ, ∀ i,
      ‖(g i : W →L[ℝ] E)‖ ≤ (2+|z i|)^d ∧ ‖((g i).symm : E →L[ℝ] W)‖ ≤ (2+|z i|)^d) :
    Rapid z (fun i x => f i (g i x)) := by
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun i => (h.smooth i).comp (g i).contDiff,fun k n => ?_⟩
  obtain ⟨d,hd⟩ := h.bound k n
  refine ⟨b*k+d+b*n,fun i j hj x => ?_⟩
  have hb' : (1:ℝ) ≤ (2+|z i|)^b := one_le_pow₀ (by linarith [abs_nonneg (z i)])
  have he : ‖x‖ ≤ (2+|z i|)^b * ‖g i x‖ := by
    conv_lhs => rw [← (g i).symm_apply_apply x]
    exact ((g i).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb i).2 (norm_nonneg _))
  have hk : 1+‖x‖ ≤ (2+|z i|)^b * (1+‖g i x‖) := by rw [mul_add,mul_one]; gcongr
  calc
    _ ≤ ((2+|z i|)^b * (1+‖g i x‖))^k *
          (‖iteratedFDeriv ℝ j (f i) (g i x)‖ * ((2+|z i|)^b)^n) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hk _) _ (norm_nonneg _) (by positivity)
      apply (jet_linear (h.smooth i) (g i).toContinuousLinearMap x j).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb i).1 j).trans (pow_le_pow_right₀ hb' hj)
    _ = ((2+|z i|)^b)^k * ((1+‖g i x‖)^k * ‖iteratedFDeriv ℝ j (f i) (g i x)‖) *
          ((2+|z i|)^b)^n := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [pow_add,pow_add,pow_mul,pow_mul]
      gcongr
      exact hd i j hj _

end QINilpotent.PaperI.Estimates

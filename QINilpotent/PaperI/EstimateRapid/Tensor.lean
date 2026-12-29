module

public import Mathlib.Analysis.Normed.Operator.Prod
public import QINilpotent.PaperI.EstimateRapid.Linear

/-! Tensor products before changing the convolution variables. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jet_contraction {g : E → W} (hg : ContDiff ℝ ∞ g) (f : F →L[ℝ] E)
    (hf : ‖f‖ ≤ 1) (x : F) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t => g (f t)) x‖ ≤ ‖iteratedFDeriv ℝ n g (f x)‖ :=
  (jet_linear hg f x n).trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hf))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem prod_weight (x : E × F) (k : ℕ) :
    (1+‖x‖)^k ≤ (1+‖x.1‖)^k * (1+‖x.2‖)^k := by
  rw [← mul_pow,Prod.norm_def]
  apply pow_le_pow_left₀ (by positivity)
  have := mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)
  cases max_choice ‖x.1‖ ‖x.2‖ with
  | inl a => rw [a]; nlinarith [norm_nonneg x.2]
  | inr a => rw [a]; nlinarith [norm_nonneg x.1]

theorem Rapid.tensor {f : I → E → ℝ} {g : I → F → ℝ}
    (h : Rapid z f) (s : Rapid z g) :
    Rapid z (fun i (x : E × F) => f i x.1 * g i x.2) := by
  have sm₁ (i : I) := (h.smooth i).comp (contDiff_fst (F := F))
  have sm₂ (i : I) := (s.smooth i).comp (contDiff_snd (E := E))
  apply Rapid.of_bound (fun i => (sm₁ i).mul (sm₂ i))
  intro k n
  obtain ⟨b,hb⟩ := h.jet k n
  obtain ⟨d,hd⟩ := s.jet k n
  refine ⟨b+d, 2^n, fun i x => ?_⟩
  let B := (2+|z i|)^b / (1+‖x.1‖)^k
  let D := (2+|z i|)^d / (1+‖x.2‖)^k
  have le : ‖iteratedFDeriv ℝ n (fun x : E × F => f i x.1 * g i x.2) x‖ ≤ 2^n * B * D := by
    apply (norm_iteratedFDeriv_mul_le (sm₁ i) (sm₂ i) x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
    apply leibniz_bound (le_refl n)
      (f := fun j => ‖iteratedFDeriv ℝ j (fun t : E × F => f i t.1) x‖)
      (g := fun j => ‖iteratedFDeriv ℝ j (fun t : E × F => g i t.2) x‖)
    · intro j hj
      exact ⟨norm_nonneg _, (jet_contraction (h.smooth i) (ContinuousLinearMap.fst ℝ E F)
        (ContinuousLinearMap.norm_fst_le _ _ _) x j).trans (hb i j hj _)⟩
    · intro j hj
      exact ⟨norm_nonneg _, (jet_contraction (s.smooth i) (ContinuousLinearMap.snd ℝ E F)
        (ContinuousLinearMap.norm_snd_le _ _ _) x j).trans (hd i j hj _)⟩
  apply (mul_le_mul (prod_weight x k) le (norm_nonneg _) (by positivity)).trans
  unfold B D
  rw [pow_add]
  exact le_of_eq (by field_simp)

end QINilpotent.PaperI.Estimates

module

public import QINilpotent.PaperI.EstimateRapid.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integration of one factor of a rapidly decreasing function. An inverse
polynomial majorant independent of the other variable also controls each
partial derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Rapid.post {f : I → E → F} (h : Rapid z f) (T : F →L[ℝ] W) :
    Rapid z (fun i x => T (f i x)) := by
  apply Rapid.of_bound (fun i => T.contDiff.comp (h.smooth i))
  intro k n
  obtain ⟨d,hd⟩ := h.bound k n
  refine ⟨d,‖T‖,fun i x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (T.norm_iteratedFDeriv_comp_left
    (h.smooth i).contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞))
    (by positivity : 0 ≤ (1+‖x‖)^k)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd i n le_rfl x) (norm_nonneg _)

variable {f : I → E × F → W}

theorem Rapid.partial (h : Rapid z f) :
    Rapid z (fun i p => (fderiv ℝ (f i) p).comp (ContinuousLinearMap.inl ℝ E F)) :=
  h.derivative.post ((ContinuousLinearMap.compL ℝ E (E × F) W).flip
    (ContinuousLinearMap.inl ℝ E F))

theorem Rapid.majorant (h : Rapid z f) (k m : ℕ) :
    ∃ d : ℕ, ∀ i x y, (1+‖x‖)^k * ‖f i (x,y)‖ ≤ (2+|z i|)^d * ((1+‖y‖)^m)⁻¹ := by
  obtain ⟨d,hd⟩ := h.bound (k+m) 0
  refine ⟨d, fun i x y => ?_⟩
  have b := hd i 0 le_rfl (x,y)
  rw [norm_iteratedFDeriv_zero,pow_add] at b
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),mul_right_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (x,y)) _) _)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le (x,y)) _) _)
    (by positivity) (by positivity)) (norm_nonneg _)) b

variable [MeasurableSpace F] (ν : Measure F) [ν.HasTemperateGrowth]

omit [NormedSpace ℝ F] in
theorem integrable_inverse :
    Integrable (fun y => ((1+‖y‖)^ν.integrablePower)⁻¹) ν := by
  convert ν.integrable_pow_neg_integrablePower using 1
  funext y
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem Rapid.majorant_integrable (h : Rapid z f) (i : I) :
    ∃ b : F → ℝ, Integrable b ν ∧ ∀ x y, ‖f i (x,y)‖ ≤ b y := by
  obtain ⟨d,hd⟩ := h.majorant 0 ν.integrablePower
  exact ⟨_,(integrable_inverse ν).const_mul ((2+|z i|)^d),
    fun x y => by simpa using hd i x y⟩

variable [BorelSpace F] [SecondCountableTopology F]

theorem Rapid.integrable (h : Rapid z f) (i : I) (x : E) :
    Integrable (fun y => f i (x,y)) ν := by
  obtain ⟨_,b,hb⟩ := h.majorant_integrable ν i
  exact b.mono' ((h.smooth i).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ (hb x))

end QINilpotent.PaperI.Estimates

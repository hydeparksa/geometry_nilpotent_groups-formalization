module

public import QINilpotent.PaperI.EstimateRapid.Majorant

/-! The marginal of a family of rapidly decreasing functions also decreases
rapidly. Differentiating in the first factor preserves the majorant argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

universe u v
variable {I : Type*} {z : I → ℝ} {E : Type u} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (ν : Measure F) [ν.HasTemperateGrowth]

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : I → E × F → W}

theorem Rapid.differentiate (h : Rapid z f) (i : I) (x : E) :
    HasFDerivAt (fun x => ∫ y, f i (x,y) ∂ν)
      (∫ y, (fderiv ℝ (f i) (x,y)).comp (ContinuousLinearMap.inl ℝ E F) ∂ν) x := by
  obtain ⟨b,hb,le⟩ := h.partial.majorant_integrable ν i
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u y => f i (u,y)) (F' := fun u y =>
      (fderiv ℝ (f i) (u,y)).comp (ContinuousLinearMap.inl ℝ E F))
    (univ_mem (f := 𝓝 x)) (Eventually.of_forall fun a => (h.integrable ν i a).1)
    (h.integrable ν i x) (h.partial.integrable ν i x).1
    (ae_of_all _ fun y u _ => le u y) hb (ae_of_all _ fun y u _ =>
      ((h.smooth i).differentiable (by simp) (u,y)).hasFDerivAt.comp u
        ((hasFDerivAt_id u).prodMk (hasFDerivAt_const y u)))

omit [BorelSpace F] [SecondCountableTopology F] in
theorem Rapid.integral_bound (h : Rapid z f) (k : ℕ) :
    ∃ (d : ℕ) (C : ℝ), ∀ i x,
      (1+‖x‖)^k * ‖∫ y, f i (x,y) ∂ν‖ ≤ C * (2+|z i|)^d := by
  obtain ⟨d,hd⟩ := h.majorant k ν.integrablePower
  refine ⟨d,∫ y, ((1+‖y‖)^ν.integrablePower)⁻¹ ∂ν,fun i x => ?_⟩
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^k),← norm_smul,
    ← integral_smul, mul_comm,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_inverse ν).const_mul _) (ae_of_all _ ?_)
  intro y
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^k)]
  exact hd i x y

end

theorem Rapid.integral_aux {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : I → E × F → W} (h : Rapid z f) (n k : ℕ) :
    (∀ i, ContDiff ℝ n (fun x => ∫ y, f i (x,y) ∂ν)) ∧
    ∃ (d : ℕ) (C : ℝ), ∀ i x, (1+‖x‖)^k *
      ‖iteratedFDeriv ℝ n (fun x => ∫ y, f i (x,y) ∂ν) x‖ ≤ C * (2+|z i|)^d := by
  induction n generalizing W with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero,norm_iteratedFDeriv_zero]
    exact ⟨fun i => (show Differentiable ℝ _ from fun x =>
      (h.differentiate ν i x).differentiableAt).continuous, h.integral_bound ν k⟩
  | succ n ih =>
    obtain ⟨sm,d,C,b⟩ := ih h.partial
    refine ⟨fun i => ?_,d,C,fun i x => ?_⟩
    · rw [Nat.cast_succ,contDiff_succ_iff_fderiv, funext fun x => (h.differentiate ν i x).fderiv]
      exact ⟨fun x => (h.differentiate ν i x).differentiableAt, by simp, sm i⟩
    · rw [← norm_iteratedFDeriv_fderiv, funext fun x => (h.differentiate ν i x).fderiv]
      exact b i x

theorem Rapid.integral {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : I → E × F → W} (h : Rapid z f) : Rapid z (fun i x => ∫ y, f i (x,y) ∂ν) := by
  apply Rapid.of_bound
  · intro i
    apply (contDiff_succ_iff_fderiv (n := ∞)).mpr
    rw [funext fun x => (h.differentiate ν i x).fderiv]
    exact ⟨fun x => (h.differentiate ν i x).differentiableAt, by simp,
      contDiff_infty.mpr (fun n => (h.partial.integral_aux ν n 0).1 i)⟩
  intro k n
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact h.integral_bound ν k
  | succ n =>
    obtain ⟨d,C,b⟩ := (h.partial.integral_aux ν n k).2
    refine ⟨d,C,fun i x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, funext fun x => (h.differentiate ν i x).fderiv]
    exact b i x

end QINilpotent.PaperI.Estimates

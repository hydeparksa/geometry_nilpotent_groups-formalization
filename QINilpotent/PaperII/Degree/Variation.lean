module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import QINilpotent.PaperII.Forms.VolumeForm

/-! The two analytic operations in the homotopy argument. We only
differentiate integrals over a fixed compact support. Integration by
parts needs vanishing just where the cut-off varies. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {χ : L → ℝ}

theorem space_zero (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {g : L → ℝ} (hg : ContDiff ℝ ∞ g) (kill : ∀ x, fderiv ℝ χ x ≠ 0 → g x = 0) (v : L) :
    (∫ x, χ x * fderiv ℝ g x v ∂ν) = 0 := by
  have t : HasCompactSupport (fun x => fderiv ℝ χ x v) :=
    (hc.fderiv ℝ).comp_left (g := fun a : L →L[ℝ] ℝ => a v) rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := ν) (f := χ) (g := g)
    (v := v)
    ((((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport t.mul_right)
    ((hχ.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right)
    ((hχ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hχ.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  have eq (x : L) : fderiv ℝ χ x v * g x = 0 := by
    by_cases h : fderiv ℝ χ x = 0
    · simp [h]
    · rw [kill x h,mul_zero]
  rw [h]
  simp [eq]

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem space_deriv {f : ℝ × L → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (x v : L) :
    fderiv ℝ (fun y => f (t,y)) x v = fderiv ℝ f (t,x) (0,v) := by
  have d := (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  exact DFunLike.congr_fun d.fderiv v

omit [FiniteDimensional ℝ L] in
theorem time_deriv (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {f : ℝ × L → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, χ x * f (s,x) ∂ν)
      (∫ x, χ x * fderiv ℝ f (t,x) (1,0) ∂ν) t := by
  have h (s : ℝ) : Continuous (fun x => χ x * f (s,x)) :=
    hχ.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
  refine compact_integral_derivative ν (F := fun s x => χ x * f (s,x))
    (d := fun s x => χ x * fderiv ℝ f (s,x) (1,0)) t h
    ((h t).integrable_of_hasCompactSupport hc.mul_right)
    ((hχ.comp continuous_snd).mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
    hc (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]) ?_
  intro x s
  exact ((hf.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).const_mul (χ x)

end QINilpotent.PaperII.Degree

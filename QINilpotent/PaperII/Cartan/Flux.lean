module

public import QINilpotent.PaperII.Cartan.Test

/-! The integrated Cartan formula for a linear combination of
homology tests. Its derivative involves just the rank-one map
sending a source direction to the test derivative times the velocity. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {F : ℝ → G → G} {T : ℝ → G → L}
    [FiniteDimensional ℝ L]
    (h : Motion e F T)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (ζ : Kernel e)
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem flux_off (x : G) (hx : x ∉ tsupport ζ.val) (k : L) :
    (gradient e ζ.val x).smulRight k = 0 := by
  have z := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e ζ.val)
    from fun a => hx (gradient_support e ζ.val a))
  simp [z]

omit [FiniteDimensional ℝ L] in
include H in
theorem flux_int {a : G → (L →L[ℝ] L) →L[ℝ] ℝ} {k : G → L}
    (ha : Continuous a) (hk : Continuous k) :
    Integrable (fun x => a x ((gradient e ζ.val x).smulRight (k x))) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ha.clm_apply (isBoundedBilinearMap_smulRight.continuous.comp
      (((test_smooth ζ).gradient H.smooth).continuous.prodMk hk))
  · apply HasCompactSupport.of_support_subset_isCompact (test_compact ζ)
    exact Function.support_subset_iff'.mpr fun x hx => by rw [flux_off ζ x hx,map_zero]

include H h hp

theorem Motion.integral_value (s : ℝ) :
    Integrable (fun x => ζ.val x * P (jacobian e (F s) x)) μ :=
  ((test_cont ζ).mul (hp.smooth.continuous.comp
    ((h.slice s).smooth_jacobian H.smooth).continuous)).integrable_of_hasCompactSupport
      (test_compact ζ).mul_right

theorem Motion.integral_flux (s : ℝ) :
    Integrable (fun x => fderiv ℝ P (jacobian e (F s) x)
        ((gradient e ζ.val x).smulRight (T s x))) μ :=
  flux_int H μ ζ ((hp.smooth.continuous_fderiv (by simp)).comp
    ((h.slice s).smooth_jacobian H.smooth).continuous)
    ((joint_continuous (f := T) (h.smooth_time H).continuous).comp
      (continuous_const.prodMk continuous_id))

theorem Motion.integral_deriv (t : ℝ) :
    HasDerivAt (fun s => ∫ x, ζ.val x * P (jacobian e (F s) x) ∂μ)
      (-(∫ x, fderiv ℝ P (jacobian e (F t) x)
        ((gradient e ζ.val x).smulRight (T t x)) ∂μ)) t := by
  induction hp with
  | const a =>
    simp only [fderiv_const_apply,FunLike.coe_zero,Pi.zero_apply,integral_zero,neg_zero]
    exact hasDerivAt_const _ _
  | coeff hc ha _ _ => exact h.integral_minor H μ ζ hc ha t
  | @add U W u w du dw =>
    have eq (s : ℝ) :
        (∫ x, ζ.val x * (U+W) (jacobian e (F s) x) ∂μ) =
          (∫ x, ζ.val x * U (jacobian e (F s) x) ∂μ) +
          (∫ x, ζ.val x * W (jacobian e (F s) x) ∂μ) := by
      simp only [Pi.add_apply,mul_add]
      exact integral_add (h.integral_value H μ ζ u s) (h.integral_value H μ ζ w s)
    simp only [eq,fderiv_add (u.smooth.differentiable (by simp) _)
      (w.smooth.differentiable (by simp) _),add_apply]
    rw [integral_add (h.integral_flux H μ ζ u t) (h.integral_flux H μ ζ w t),neg_add]
    exact du.add dw
  | smul a u du =>
    simp only [Pi.smul_apply,fderiv_const_smul (u.smooth.differentiable (by simp) _) a,
      smul_apply,smul_eq_mul,mul_left_comm _ a,integral_const_mul,
      ← mul_neg]
    exact du.const_mul a

end QINilpotent.PaperII.Cartan

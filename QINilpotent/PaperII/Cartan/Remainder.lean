module

public import QINilpotent.PaperII.Cartan.Flux
public import QINilpotent.PaperII.Contact.Local

/-! Subtract the first variation in distributional form. The plus
sign in the remainder accounts for integration by parts. -/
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

noncomputable def linearTerm (μ : Measure G) (ζ : Kernel e) (P : (L →L[ℝ] L) → ℝ)
    (k : G → L) :=
  ∫ x, fderiv ℝ P (ContinuousLinearMap.id ℝ L) ((gradient e ζ.val x).smulRight (k x)) ∂μ

noncomputable def remainder (μ : Measure G) (ζ : Kernel e) (P : (L →L[ℝ] L) → ℝ) (f : G → G) :=
  (∫ x, ζ.val x * P (jacobian e f x) ∂μ) + linearTerm μ ζ P (Stratified.displacement e f)

noncomputable def fluxError (e : ExpChart G L) (P : (L →L[ℝ] L) → ℝ)
    (ξ : L →L[ℝ] ℝ) (k : L) (J : L →L[ℝ] L) (v : L) :=
  fderiv ℝ P (ContinuousLinearMap.id ℝ L) (ξ.smulRight (e.psi k v)) -
    fderiv ℝ P J (ξ.smulRight v)

include H h

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem Motion.smooth_log :
    ContDiff ℝ ∞ (fun p : ℝ × L => Stratified.displacement e (F p.1) (e.exp p.2)) := by
  simpa only [family,Function.comp_def,Function.uncurry,ExpChart.relative,
    e.exp.apply_symm_apply,Stratified.displacement] using!
    (ExpChart.smooth_relative H.smooth).comp (contDiff_snd.prodMk h.sm)

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem Motion.log_deriv (s : ℝ) (x : G) :
    HasDerivAt (fun t => Stratified.displacement e (F t) x) (e.psi (Stratified.displacement e (F s) x) (T s x)) s :=
  ((h.vel s x).translate x⁻¹).log H.smooth

omit [FiniteDimensional ℝ L] in
theorem Motion.linear_deriv (P : (L →L[ℝ] L) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => linearTerm μ ζ P (Stratified.displacement e (F s)))
      (linearTerm μ ζ P (fun x => e.psi (Stratified.displacement e (F t) x) (T t x))) t := by
  let a := fderiv ℝ P (ContinuousLinearMap.id ℝ L)
  have gr : ContDiff ℝ ∞ (gradient e ζ.val ∘ e.exp) :=
    (test_smooth ζ).gradient H.smooth
  refine compact_variation (e := e) μ (K := tsupport ζ.val)
    (f := fun s x => a ((gradient e ζ.val x).smulRight (Stratified.displacement e (F s) x)))
    (d := fun s x => a ((gradient e ζ.val x).smulRight
      (e.psi (Stratified.displacement e (F s) x) (T s x)))) (test_compact ζ)
    (a.contDiff.comp ((gr.comp contDiff_snd).smulRight (h.smooth_log H)))
    (fun s x hx => by rw [flux_off ζ x hx,map_zero]) ?_ t
  intro s x
  exact (a.comp (StrongDual.smulRightL ℝ L L (gradient e ζ.val x))).hasFDerivAt.comp_hasDerivAt s
    (h.log_deriv H s x)

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem Motion.dot_continuous (t : ℝ) :
    Continuous (fun x => e.psi (Stratified.displacement e (F t) x) (T t x)) := by
  have sm := ((ExpChart.smooth_psi H.smooth).comp (h.smooth_log H)).clm_apply (h.smooth_time H)
  exact (joint_continuous (f := fun s x => e.psi (Stratified.displacement e (F s) x) (T s x))
    (e := e) sm.continuous).comp ((continuous_const (y := t)).prodMk continuous_id)

include hp

theorem Motion.error_int (t : ℝ) :
    Integrable (fun x => fluxError e P (gradient e ζ.val x) (Stratified.displacement e (F t) x)
      (jacobian e (F t) x) (T t x)) μ := by
  exact (flux_int H μ ζ (continuous_const (y := fderiv ℝ P (ContinuousLinearMap.id ℝ L)))
    (h.dot_continuous H t)).sub
      (h.integral_flux H μ ζ hp t)

theorem Motion.remainder_deriv (t : ℝ) :
    HasDerivAt (fun s => remainder μ ζ P (F s))
      (∫ x, fluxError e P (gradient e ζ.val x) (Stratified.displacement e (F t) x)
        (jacobian e (F t) x) (T t x) ∂μ) t := by
  refine ((h.integral_deriv H μ ζ hp t).add (h.linear_deriv H μ ζ P t)).congr_deriv ?_
  have a := flux_int H μ ζ (continuous_const (y := fderiv ℝ P (ContinuousLinearMap.id ℝ L)))
    (h.dot_continuous H t)
  rw [add_comm,← sub_eq_add_neg,linearTerm,← integral_sub a (h.integral_flux H μ ζ hp t)]
  rfl

end QINilpotent.PaperII.Cartan

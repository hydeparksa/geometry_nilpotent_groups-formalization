module

public import QINilpotent.PaperII.Cartan.Taylor
public import QINilpotent.PaperII.Contact.Velocity

/-! At a smooth map the gradient of its displacement is the sum
of an inner derivation and a corrected Jacobian difference. Integration
by parts moves the scalar cut-off derivative to the displacement. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    {F : G → G} {k : G → L} {ζ : Kernel e}
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)

include H

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem smooth_displacement (hf : smoothMap e F) : smooth e (Stratified.displacement e F) := by
  have sm : ContDiff ℝ ∞ ((e.exp.symm ∘ F) ∘ e.exp) := hf
  simpa only [smooth,Function.comp_def,Function.uncurry,ExpChart.relative,
    e.exp.apply_symm_apply,Stratified.displacement,id_eq] using!
    (ExpChart.smooth_relative H.smooth).comp (contDiff_id.prodMk sm)

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem space_velocity (hf : smoothMap e F) (x : G) (v : L) :
    e.leftVelocity (fun s : ℝ => F (x * e.exp (s • v))) (jacobian e F x v) 0 := by
  simpa only [ExpChart.leftVelocity,zero_smul,e.zero,mul_one] using!
    field_zero H.smooth (hf.relative H.smooth x) x v

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ L] in
theorem log_gradient (hf : smoothMap e F) (x : G) :
    gradient e (Stratified.displacement e F) x =
      e.ad (Stratified.displacement e F x) +
        (e.psi (Stratified.displacement e F x)).comp
          (jacobian e F x - ContinuousLinearMap.id ℝ L) := by
  ext v
  have a := ExpChart.relative_velocity H.smooth (Stratified.line_velocity e x v 0)
    (space_velocity H hf x v)
  simp only [zero_smul,e.zero,mul_one] at a
  exact (field_zero H.smooth (smooth_displacement H hf) x v).unique a

theorem by_parts (hk : smooth e k) (ζ : Kernel e) (a : (L →L[ℝ] L) →L[ℝ] ℝ) :
    (∫ x, a ((gradient e ζ.val x).smulRight (k x)) ∂μ) =
      -(∫ x, ζ.val x * a (gradient e k x) ∂μ) := by
  have hz := test_smooth ζ
  have hc := test_compact ζ
  have hs : smooth e (fun x => ζ.val x • k x) := ContDiff.smul hz hk
  have compact : HasCompactSupport (fun x => ζ.val x • k x) := hc.smul_right
  have eq (x : G) : a (gradient e (fun y => ζ.val y • k y) x) =
      a ((gradient e ζ.val x).smulRight (k x)) + ζ.val x * a (gradient e k x) := by
    have d := fderiv_fun_smul ((smoothLaw.translate H.smooth hz x).differentiable (by simp) 0)
      ((smoothLaw.translate H.smooth hk x).differentiable (by simp) 0)
    simp only [e.zero,mul_one] at d
    unfold gradient
    rw [d,map_add,map_smul,add_comm]
    rfl
  have i : Integrable (fun x => ζ.val x * a (gradient e k x)) μ :=
    ((test_cont ζ).mul (a.continuous.comp (hk.gradient H.smooth).continuous))
      |>.integrable_of_hasCompactSupport hc.mul_right
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (flux_int H μ ζ continuous_const hk.continuous) i]
  simp_rw [← eq]
  rw [a.integral_comp_comm (gradient_int H μ hs compact),integral_gradient_zero H μ hs compact,
    map_zero]

include hp in
theorem HomologyTest.remainder_formula (hf : smoothMap e F) (ζ : Kernel e) :
    remainder μ ζ P F =
      ∫ x, ζ.val x * (P (jacobian e F x) -
        fderiv ℝ P (ContinuousLinearMap.id ℝ L) (gradient e (Stratified.displacement e F) x)) ∂μ := by
  have hk := smooth_displacement H hf
  have i (u : G → ℝ) (hu : Continuous u) : Integrable (fun x => ζ.val x * u x) μ :=
    ((test_cont ζ).mul hu).integrable_of_hasCompactSupport (test_compact ζ).mul_right
  simp only [remainder,linearTerm,by_parts H μ hk,mul_sub]
  rw [← sub_eq_add_neg]
  exact (integral_sub (i _ (hp.smooth.continuous.comp (hf.smooth_jacobian H.smooth).continuous))
    (i _ ((fderiv ℝ P (ContinuousLinearMap.id ℝ L)).continuous.comp
      (hk.gradient H.smooth).continuous))).symm

end QINilpotent.PaperII.Cartan

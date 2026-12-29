module

public import QINilpotent.PaperII.Kernel.Decomposition
public import QINilpotent.PaperII.Carnot.Scaling

/-! Mass-preserving dilation of tests. The change of variables
uses the determinant of the linear dilation, with no choice of basis
or explicit formula for the homogeneous dimension. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} {r : ℝ}

abbrev Kernel (e : ExpChart G L) := Test e univ

noncomputable def rescale (D : Dilations G) (hr : 0 < r) (φ : Kernel e) : Kernel e := by
  let d : G ≃ₜ G := ⟨(D.δ r⁻¹).toEquiv,D.continuous (inv_pos.mpr hr),
    D.symm_continuous (inv_pos.mpr hr)⟩
  let a := |(D.linear e r).det|⁻¹
  refine ⟨fun y => a • φ.val (D.δ r⁻¹ y),?_,
    ((test_compact φ).comp_homeomorph d).smul_left (f := fun _ => a),subset_univ _⟩
  have sm := (contDiff_const (c := a)).smul
    ((value_smooth φ).comp (D.linear e r⁻¹).contDiff)
  simpa only [smooth,Function.comp_def,value,D.linear_exp e (inv_pos.mpr hr)] using! sm

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (H : Stratified e D i c)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

include H in
theorem integral_rescale (hr : 0 < r) (φ : Kernel e) (p : L → E) :
    (∫ x, value (rescale D hr φ) x • p x ∂ν) =
    ∫ x, value φ x • p (D.linear e r x) ∂ν := by
  have sur : Function.Surjective (D.linear e r) := by
    intro x
    refine ⟨D.linear e r⁻¹ x,e.exp.injective ?_⟩
    rw [D.linear_exp e hr,D.linear_exp e (inv_pos.mpr hr),H.generates.inverse hr]
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := D.linear e r)
    (f' := fun _ => D.linear e r) ν MeasurableSet.univ
    (fun x _ => (D.linear e r).hasFDerivAt.hasFDerivWithinAt)
    (linear_injective e D hr).injOn (fun x => value (rescale D hr φ) x • p x)
  rw [image_univ,sur.range_eq,setIntegral_univ,setIntegral_univ] at eq
  refine eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  have inv : D.δ r⁻¹ (D.δ r (e.exp x)) = e.exp x := by
    rw [← H.generates.symm hr,MulEquiv.symm_apply_apply]
  simp only [value,rescale,D.linear_exp e hr,inv,smul_smul,smul_eq_mul,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr (det_linear_ne e D hr))]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsHaarMeasure μ] in
theorem integral_chart (e : ExpChart G L) (f : G → E) :
    (∫ y, f y ∂μ) = ∫ x, f (e.exp x) ∂μ.map e.exp.symm := by
  rw [e.exp.symm.measurableEmbedding.integral_map]
  simp only [e.exp.apply_symm_apply]

include H in
theorem integral_rescale_group (hr : 0 < r) (φ : Kernel e) (f : G → E) :
    (∫ y, (rescale D hr φ).val y • f y ∂μ) =
    ∫ y, φ.val y • f (D.δ r y) ∂μ := by
  have := haar_log e D μ H.smooth
  rw [integral_chart μ e,integral_chart μ e (fun y => φ.val y • f (D.δ r y))]
  simpa only [value,Function.comp_apply,D.linear_exp e hr] using integral_rescale H (μ.map e.exp.symm) hr φ (f ∘ e.exp)

end QINilpotent.PaperII.Weak

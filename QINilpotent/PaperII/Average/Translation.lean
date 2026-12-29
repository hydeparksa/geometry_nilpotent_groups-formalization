module

public import QINilpotent.PaperII.Average.Derivative

/-! A smooth compactly supported kernel makes a vector Lipschitz
along exponential lines. The constant only uses the integral of the
norm of the differential of the reflected kernel. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
    (law : smoothLaw e)

noncomputable def variation (μ : Measure G) (φ : Kernel e) :=
  ∫ x, ‖gradient e (reflect φ).val x‖ ∂μ

omit [BorelSpace G] [IsHaarMeasure μ] [IsInvInvariant μ] [SecondCountableTopology G] in
theorem variation_nonneg (φ : Kernel e) : 0 ≤ variation μ φ := integral_nonneg fun _ => norm_nonneg _

omit [SecondCountableTopology G] in
theorem cost_diff (φ : Kernel e) (v : L) :
    cost μ (diff law v φ) ≤ variation μ φ * ‖v‖ := by
  let ψ := reflect φ
  have supp : tsupport (gradient e ψ.val) ⊆ tsupport ψ.val := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x h
    by_contra hn
    apply h
    apply ContinuousLinearMap.ext
    intro w
    exact image_eq_zero_of_notMem_tsupport (f := field e w ψ.val)
      (fun hw => hn (field_support law (test_smooth ψ) w hw))
  have hi : Integrable (fun y => ‖gradient e ψ.val y‖) μ :=
    (((test_smooth ψ).gradient law).continuous.integrable_of_hasCompactSupport
      ((test_compact ψ).of_isClosed_subset (isClosed_tsupport _) supp)).norm
  have hv := ((test_cont (testField law univ v ψ)).integrable_of_hasCompactSupport
    (μ := μ) (test_compact _)).norm
  change (∫ y, ‖field e v ψ.val y⁻¹‖ ∂μ) ≤ _
  rw [integral_inv_eq_self (fun y => ‖field e v ψ.val y‖),variation,← integral_mul_const]
  exact integral_mono hv (hi.mul_const _) (fun x => (gradient e ψ.val x).le_opNorm v)

include law in
theorem translation (φ : Kernel e) (u : E) (v : L) :
    ‖ρ.act (e.exp v) (ρ.average μ φ u) - ρ.average μ φ u‖ ≤ variation μ φ * ‖v‖ * ‖u‖ := by
  have d := ρ.deriv_avg μ law φ u v
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (d s).hasDerivWithinAt) (C := variation μ φ * ‖v‖ * ‖u‖)
    (fun s _ => (ρ.norm _ _).le.trans ((ρ.young μ _ u).trans
      (mul_le_mul_of_nonneg_right (cost_diff μ law φ v) (norm_nonneg _))))
    (mem_univ 0) (mem_univ 1)
  simpa only [one_smul,zero_smul,e.zero,ρ.one,sub_zero,norm_one,mul_one] using h

end OrthogonalAction
end QINilpotent.PaperII

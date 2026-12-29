module

public import QINilpotent.PaperII.Mean.Covariance

/-! The mean is the unique solution of red:mean. Moving the dilation
and the translation to the kernel keeps the given map fixed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

noncomputable def weight (D : Dilations G) (r : ℝ) (x y : G) : ℝ :=
  |(D.linear e r).det|⁻¹ * φ.test.val (D.δ r⁻¹ (x⁻¹ * y))

omit [FiniteDimensional ℝ L] [BorelSpace G] [IsHaarMeasure μ] in
theorem weight_cont (D : Dilations G) (hr : 0 < r) (x : G) : Continuous (φ.weight D r x) :=
  continuous_const.mul ((test_cont φ.test).comp ((D.continuous (inv_pos.mpr hr)).comp
    (continuous_const.mul continuous_id)))

omit [FiniteDimensional ℝ L] [BorelSpace G] [IsHaarMeasure μ] in
theorem weight_compact (D : Dilations G) (hr : 0 < r) (x : G) :
    HasCompactSupport (φ.weight D r x) :=
  (test_compact (Weak.rescale D hr φ.test)).comp_homeomorph (Homeomorph.mulLeft x⁻¹)

include H in
theorem weight_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) (x : G) (f : G → E) :
    (∫ y, φ.weight D r x y • f y ∂μ) = ∫ y, φ.test.val y • f (x * D.δ r y) ∂μ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  rw [← integral_mul_left_eq_self (μ := μ) _ x]
  have eq (y : G) : φ.weight D r x (x*y) = (Weak.rescale D hr φ.test).val y := by
    rw [weight,inv_mul_cancel_left]
    rfl
  simp only [eq]
  exact integral_rescale_group H μ hr φ.test (fun y => f (x*y))

include H in
theorem weight_mass (hr : 0 < r) (x : G) : (∫ y, φ.weight D r x y ∂μ) = 1 := by
  simpa only [smul_eq_mul,mul_one,φ.mass] using φ.weight_integral H hr x (fun _ => (1 : ℝ))

theorem equation (hf : Continuous F) (hr : 0 < r) (x z : G) :
    φ.mean H F r x = z ↔
      (∫ y, φ.weight D r x y • e.exp.symm (z⁻¹ * F y) ∂μ) = 0 := by
  rw [φ.weight_integral H hr]
  exact φ.mean_iff H hf hr x z

theorem weighted (hf : Continuous F) (hr : 0 < r) (x : G) :
    φ.mean H F r x = H.central.centre μ (φ.weight D r x) F := by
  rw [φ.equation H hf hr]
  exact H.central.centre_eq μ (φ.weight_cont D hr x) (φ.weight_compact D hr x)
    (φ.weight_mass H hr x) hf

theorem log_mean (hf : Continuous F) (hr : 0 < r) (x : G) :
    e.exp.symm (φ.mean H F r x) =
      CentralFiltration.logMean e μ (φ.weight D r x) (e.exp.symm ∘ F) c := by
  rw [φ.weighted H hf hr,CentralFiltration.centre,e.exp.symm_apply_apply]

end Mollifier
end QINilpotent.PaperII

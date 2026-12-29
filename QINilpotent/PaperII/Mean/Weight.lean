module

public import QINilpotent.PaperII.Mean.Equation
public import QINilpotent.PaperII.Volume.Dimension
public import QINilpotent.PaperII.Differentiation.Vertical

/-! Logarithmic time makes the scale parameter unrestricted. Near
a compact set of parameters all the weights have common compact support. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (H : Stratified e D i c)

omit [MeasurableSpace G] [BorelSpace G] in
include H in
theorem Stratified.smooth_dilation :
    ContDiff ℝ ∞ (fun p : ℝ × L => D.linear e (Real.exp p.1) p.2) := by
  have eq (p : ℝ × L) : D.linear e (Real.exp p.1) p.2 =
      ∑ j ∈ Finset.range c, (Real.exp p.1)^(j+1) • H.layer j p.2 := by
    conv => lhs; rw [← H.sum_layers (D.linear e _ _)]
    simp_rw [H.layer_scale _ (Real.exp_pos _)]
  simp_rw [eq]
  apply ContDiff.sum
  intro j _
  exact (contDiff_fst.exp.pow _).smul ((H.layer j).toContinuousLinearMap.contDiff.comp contDiff_snd)

omit [MeasurableSpace G] [BorelSpace G] in
include H in
theorem Stratified.cont_dilation :
    Continuous (fun p : ℝ × G => D.δ (Real.exp p.1) p.2) := by
  have h := e.exp.continuous.comp (H.smooth_dilation.continuous.comp
    (continuous_fst.prodMk (e.exp.symm.continuous.comp (continuous_snd (X := ℝ)))))
  simpa only [Function.comp_def,D.linear_exp e (Real.exp_pos _),e.exp.apply_symm_apply] using h

namespace Mollifier
variable (φ : Mollifier e μ)

noncomputable def chartWeight (D : Dilations G) (z : (ℝ × L) × L) : ℝ :=
  φ.weight D (Real.exp z.1.1) (e.exp z.1.2) (e.exp z.2)

omit [BorelSpace G] [IsHaarMeasure μ] in
include H in
theorem smooth_weight : ContDiff ℝ ∞ (φ.chartWeight D) := by
  have eq (z : (ℝ × L) × L) : φ.chartWeight D z =
      (Real.exp (-z.1.1))^H.dimension *
        value φ.test (D.linear e (Real.exp (-z.1.1)) (e.product (-z.1.2,z.2))) := by
    rw [chartWeight,weight,H.det_dilation (Real.exp_pos _),abs_of_pos (by positivity),
      value,D.linear_exp e (Real.exp_pos _),Real.exp_neg,inv_pow]
    simp only [ExpChart.product,e.exp.apply_symm_apply,e.neg]
  unfold chartWeight at eq ⊢
  simp_rw [eq]
  exact (contDiff_fst.fst.neg.exp.pow _).mul ((value_smooth φ.test).comp
    (H.smooth_dilation.comp (contDiff_fst.fst.neg.prodMk
      (H.smooth.comp (contDiff_fst.snd.neg.prodMk contDiff_snd)))))

omit [BorelSpace G] [IsHaarMeasure μ] in
include H in
theorem support_window {U : Set (ℝ × L)} (hu : IsCompact U) :
    ∃ K : Set G, IsCompact K ∧ ∀ p ∈ U, ∀ y ∉ K, φ.weight D (Real.exp p.1) (e.exp p.2) y = 0 := by
  let m := fun a : (ℝ × L) × G => e.exp a.1.2 * D.δ (Real.exp a.1.1) a.2
  have cm : Continuous m :=
    (e.exp.continuous.comp continuous_fst.snd).mul
      (H.cont_dilation.comp (continuous_fst.fst.prodMk continuous_snd))
  refine ⟨_,(hu.prod (test_compact φ.test)).image cm,fun p hp y hy => ?_⟩
  let w := D.δ (Real.exp p.1)⁻¹ ((e.exp p.2)⁻¹ * y)
  have hz : φ.test.val w = 0 := by
    by_contra hn
    apply hy
    refine ⟨(p,w),⟨hp,subset_tsupport _ hn⟩,?_⟩
    simp only [m,w,H.generates.inverse (Real.exp_pos _),mul_inv_cancel_left]
  exact mul_eq_zero_of_right _ hz

end Mollifier
end QINilpotent.PaperII

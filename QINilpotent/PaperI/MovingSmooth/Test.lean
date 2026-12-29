module

public import QINilpotent.PaperII.Average.Derivative
public import QINilpotent.PaperII.Mean.Mollifier
public import QINilpotent.PaperI.MovingFibre.Oscillation

/-! Scalar tests and their estimates on a fixed compact support. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {X W : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart X W}
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsHaarMeasure μ]

noncomputable def test (φ : Kernel a) (f : X → ℝ) := ∫ y, φ.val y * f y ∂μ

omit [BorelSpace X] [IsHaarMeasure μ] in
theorem test_const (φ : Kernel a) (s : ℝ) :
    test μ φ (fun _ => s) = (∫ y, φ.val y ∂μ) * s := integral_mul_const _ _

theorem test_sub (φ : Kernel a) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    test μ φ (fun y => f y - g y) = test μ φ f - test μ φ g := by
  simp only [test,mul_sub]
  exact integral_sub (test_integrable μ φ hf) (test_integrable μ φ hg)

theorem test_add (φ : Kernel a) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    test μ φ (fun y => f y + g y) = test μ φ f + test μ φ g := by
  simp only [test,mul_add]
  exact integral_add (test_integrable μ φ hf) (test_integrable μ φ hg)

omit [BorelSpace X] [IsHaarMeasure μ] in
theorem test_mul (φ : Kernel a) (r : ℝ) (f : X → ℝ) :
    test μ φ (fun y => r * f y) = r * test μ φ f := by
  simp only [test,mul_left_comm _ r,integral_const_mul]

theorem test_le (φ : Kernel a) {f : X → ℝ} {M : ℝ} (hf : Continuous f)
    (h : ∀ y ∈ tsupport φ.val, |f y| ≤ M) :
    |test μ φ f| ≤ OrthogonalAction.cost μ φ * M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [OrthogonalAction.cost,← integral_mul_const]
  apply integral_mono (test_integrable μ φ hf).norm
    (((test_cont φ).integrable_of_hasCompactSupport (test_compact φ)).norm.mul_const _)
  intro x
  change ‖φ.val x * f x‖ ≤ ‖φ.val x‖ * M
  rw [norm_mul,Real.norm_eq_abs (f x)]
  by_cases hx : x ∈ tsupport φ.val
  · exact mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem test_continuous [LocallyCompactSpace X] (φ : Kernel a) {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [LocallyCompactSpace Y] {f : Y → X → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun p => test μ φ (f p)) := by
  let g (p : Y) (x : X) := φ.val x * f p x
  have hc : Continuous (Function.uncurry g) :=
    ((test_cont φ).comp continuous_snd).mul hf
  have e (p : Y) : test μ φ (f p) = ∫ y in tsupport φ.val, g p y ∂μ := by
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])).symm
  simp_rw [e]
  exact continuous_parametric_integral_of_continuous hc (test_compact φ)

end QINilpotent.PaperI.Moving

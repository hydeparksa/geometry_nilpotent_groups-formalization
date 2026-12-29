module

public import QINilpotent.PaperI.MovingSmooth.Directional

/-! Free convolution, at an arbitrary real scale. Each horizontal derivative costs the reciprocal of the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

noncomputable def smoothAt (φ : Kernel W.e) (r : ℝ) (f : W.G → ℝ) (x : W.G) :=
  test μ φ (fun y => f (x * W.D.δ r y))

noncomputable def cut (u : V) := OrthogonalAction.diff W.H.smooth (W.i u)

noncomputable def grad (φ : Kernel W.e) (r : ℝ) (u : V) (f : W.G → ℝ) (x : W.G) :=
  r⁻¹ * smoothAt W μ (cut W u φ) r f x

noncomputable def mixed (φ : Kernel W.e) (r : ℝ) (u v : V) (f : W.G → ℝ) (x : W.G) :=
  r⁻¹ * grad W μ (cut W u φ) r v f x

theorem cut_zero (φ : Kernel W.e) (u : V) :
    (∫ y, (cut W u φ).val y ∂μ) = 0 :=
  OrthogonalAction.integral_diff μ W.H.smooth φ _

omit [MeasurableSpace W.G] [BorelSpace W.G] in
theorem scale_line {r : ℝ} (hr : 0 < r) (u : V) (t : ℝ) :
    W.D.δ r (W.e.exp (t • W.i u)) = W.e.exp ((r*t) • W.i u) := by
  rw [← map_smul W.i,W.H.scale hr,map_smul W.i,map_smul W.i,smul_smul]

variable {r : ℝ} (hr : 0 < r) {f : W.G → ℝ} (hf : Continuous f)
include hr hf

omit [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem smoothAt_cont (φ : Kernel W.e) : Continuous (smoothAt W μ φ r f) := by
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  exact test_continuous μ φ (hf.comp (continuous_fst.mul ((W.D.continuous hr).comp continuous_snd)))

omit [IsMulRightInvariant μ] in
theorem smoothAt_grad (φ : Kernel W.e) (u : V) :
    Directional W.e (W.i u) (smoothAt W μ φ r f) (grad W μ φ r u f) := by
  refine ⟨smoothAt_cont W μ hr hf φ,
    continuous_const.mul (smoothAt_cont W μ hr hf _),fun x => ?_⟩
  let F (z : W.G) := f (x * W.D.δ r z)
  have hc : Continuous F := hf.comp (continuous_const.mul (W.D.continuous hr))
  have hd := left_deriv μ W.H.smooth φ (W.i u) hc
  have ht := hd.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul r⁻¹) (by simp)
  have eq (s : ℝ) (y : W.G) : F (W.e.exp ((r⁻¹*s) • W.i u)*y) =
      f ((x * W.e.exp (s • W.i u)) * W.D.δ r y) := by
    unfold F
    rw [map_mul,scale_line W hr,← mul_assoc r,mul_inv_cancel₀ hr.ne',one_mul,mul_assoc]
  simp only [Function.comp_def,eq,mul_one] at ht
  rw [mul_comm] at ht
  exact ht

omit [IsMulRightInvariant μ] in
theorem grad_mixed (φ : Kernel W.e) (u v : V) :
    Directional W.e (W.i v) (grad W μ φ r u f) (mixed W μ φ r u v f) :=
  (smoothAt_grad W μ hr hf (cut W u φ) v).scale r⁻¹

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperI.MovingProduct.Basic

/-! Integration by parts in the free variable. This gives exactly one inverse power of the outer radius. -/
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

noncomputable def weight (χ : Kernel W.e) (R : ℝ) (f : W.G → ℝ) :=
  test μ χ (fun y => f (W.D.δ R y))

variable {R : ℝ} (hR : 0 < R)
include hR

omit [MeasurableSpace W.G] [BorelSpace W.G] in
theorem scale_directional {v : V} {f g : W.G → ℝ} (h : Directional W.e (W.i v) f g) :
    Directional W.e (W.i v) (fun x => f (W.D.δ R x)) (fun x => R * g (W.D.δ R x)) := by
  refine ⟨h.cont.comp (W.D.continuous hR),continuous_const.mul
    (h.deriv.comp (W.D.continuous hR)),fun x => ?_⟩
  have hd := (h.along (W.D.δ R x)).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul R) (by simp)
  simp only [map_mul,scale_line W hR]
  rwa [Function.comp_def,mul_one,mul_comm _ R] at hd

omit [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem weight_sub (χ : Kernel W.e) {f g : W.G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weight W μ χ R (fun x => f x - g x) = weight W μ χ R f - weight W μ χ R g :=
  test_sub μ _ (hf.comp (W.D.continuous hR)) (hg.comp (W.D.continuous hR))

omit [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem weight_add (χ : Kernel W.e) {f g : W.G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weight W μ χ R (fun x => f x + g x) = weight W μ χ R f + weight W μ χ R g :=
  test_add μ _ (hf.comp (W.D.continuous hR)) (hg.comp (W.D.continuous hR))

omit [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem weight_le (χ : Kernel W.e) {f : W.G → ℝ} {M : ℝ}
    (hf : Continuous f) (h : ∀ x, |f x| ≤ M) :
    |weight W μ χ R f| ≤ OrthogonalAction.cost μ χ * M :=
  test_le μ _ (hf.comp (W.D.continuous hR)) (fun _ _ => h _)

omit [IsInvInvariant μ] in
theorem integrate_scale (χ : Kernel W.e)
    {v : V} {f g : W.G → ℝ} (h : Directional W.e (W.i v) f g) :
    weight W μ χ R g =
      -(weight W μ (testField W.H.smooth univ (W.i v) χ) R f) / R := by
  have eq := (scale_directional W hR h).integrate μ W.H.smooth χ
  rw [test_mul,mul_comm] at eq
  exact (eq_div_iff hR.ne').mpr eq

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperI.MovingSmooth.Test

/-! Signed right derivatives of scalar tests, by reflection and the moving test formula. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open OrthogonalAction

variable {X W : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart X W}
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsHaarMeasure μ]
variable [IsTopologicalGroup X] [IsInvInvariant μ] (law : smoothLaw a)

theorem left_test (φ : Kernel a) (v : W) (f : X → ℝ) (t : ℝ) :
    test μ φ (fun y => f (a.exp (t • v) * y)) =
      ∫ y, (Weak.shift law (-v) t (reflect φ)).val y • f y⁻¹ ∂μ := by
  let z := a.exp (t • v)
  have eq (y : X) : (Weak.shift law (-v) t (reflect φ)).val (z*y)⁻¹ = φ.val y := by
    rw [Weak.shift_val,neg_smul,smul_neg,neg_neg,reflect_val]
    change φ.val (((z * y)⁻¹ * z)⁻¹) = _
    simp [mul_assoc]
  rw [← integral_inv_eq_self (fun y => (Weak.shift law (-v) t (reflect φ)).val y • f y⁻¹) μ,
    ← integral_mul_left_eq_self (fun y => (Weak.shift law (-v) t (reflect φ)).val y⁻¹ •
      f y⁻¹⁻¹) z]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [eq,inv_inv,smul_eq_mul]; rfl)

theorem left_deriv (φ : Kernel a) (v : W) {f : X → ℝ} (hf : Continuous f) :
    HasDerivAt (fun t : ℝ => test μ φ (fun y => f (a.exp (t • v) * y)))
      (test μ (diff law v φ) f) 0 := by
  let g : C(X,ℝ) := ⟨fun y => f y⁻¹,hf.comp continuous_inv⟩
  have der := moving_vector μ law g (-v) (reflect φ) 0
  have eq : test μ (diff law v φ) f =
      test μ (diff law v φ) (fun y => f (a.exp ((0:ℝ) • v) * y)) := by
    simp [a.zero]
  rw [eq,left_test μ law]
  simp_rw [left_test μ law]
  simpa only [Weak.shift_val,map_neg,LinearMap.neg_apply,Submodule.coe_neg,Pi.neg_apply,neg_neg,
    diff,LinearMap.comp_apply,reflect_twice] using! der

theorem vanishes (φ : Kernel a) (v : W) {f : X → ℝ} (hf : Continuous f)
    (h : ∀ (t : ℝ) y, f (a.exp (t • v) * y) = f y) :
    test μ (diff law v φ) f = 0 := by
  have d := left_deriv μ law φ v hf
  simp_rw [h] at d
  exact d.unique (hasDerivAt_const _ _)

end QINilpotent.PaperI.Moving

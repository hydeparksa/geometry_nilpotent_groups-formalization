module

public import QINilpotent.PaperI.MovingSmooth.Window

/-! Uniform smoothing and derivative estimates from the Lipschitz bound alone. -/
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

omit [MeasurableSpace W.G] [BorelSpace W.G] in
theorem scale_increment {K : ℝ≥0} {f : W.G → ℝ} (hf : LipschitzWith K f)
    {r : ℝ} (hr : 0 < r) (x y : W.G) :
    |f (x * W.D.δ r y) - f x| ≤ K * dist 1 y * r := by
  rw [← Real.dist_eq,dist_comm]
  apply (hf.dist_le_mul _ _).trans
  have he := dist_mul_left x (W.D.δ r 1) (W.D.δ r y)
  rw [W.D.scale hr,map_one,mul_one] at he
  rw [he]
  exact le_of_eq (by ring)

omit [IsInvInvariant μ] [IsMulRightInvariant μ] in
theorem smoothAt_linear (φ : Kernel W.e) (K : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : W.G → ℝ}, LipschitzWith K f → ∀ {r : ℝ}, 0 < r → ∀ x,
      |smoothAt W μ φ r f x - (∫ y, φ.val y ∂μ) * f x| ≤ B * r := by
  obtain ⟨A,hA⟩ := (test_compact φ).exists_bound_of_continuousOn
    ((continuous_const (y := (1:W.G))).dist continuous_id').continuousOn
  have hc := OrthogonalAction.cost_nonneg μ φ
  refine ⟨OrthogonalAction.cost μ φ * K * |A|,by positivity,?_⟩
  intro f hf r hr x
  have cont : Continuous (fun y => f (x * W.D.δ r y)) := hf.continuous.comp ((continuous_const (y := x)).mul (W.D.continuous hr))
  rw [smoothAt,← test_const μ φ (f x),← test_sub μ φ cont continuous_const,
    mul_assoc,mul_assoc]
  apply test_le μ φ (cont.sub continuous_const)
  intro y hy
  have le : dist 1 y ≤ |A| := by
    have hh := hA y hy
    rw [Real.norm_of_nonneg dist_nonneg] at hh
    exact hh.trans (le_abs_self _)
  rw [← mul_assoc]
  exact (scale_increment W hf hr x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le K.coe_nonneg) hr.le)

theorem grad_bound (φ : Kernel W.e) (u : V) (K : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : W.G → ℝ}, LipschitzWith K f → ∀ {r : ℝ}, 0 < r → ∀ x,
      |grad W μ φ r u f x| ≤ B := by
  obtain ⟨B,hB,h⟩ := smoothAt_linear W μ (cut W u φ) K
  refine ⟨B,hB,?_⟩
  intro f hf r hr x
  have le := h hf hr x
  rw [cut_zero,zero_mul,sub_zero] at le
  rw [grad,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_comm]
  exact le

theorem mixed_bound (φ : Kernel W.e) (u v : V) (K : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : W.G → ℝ}, LipschitzWith K f → ∀ {r : ℝ}, 0 < r → ∀ x,
      |mixed W μ φ r u v f x| ≤ B/r := by
  obtain ⟨B,hB,h⟩ := grad_bound W μ (cut W u φ) v K
  refine ⟨B,hB,?_⟩
  intro f hf r hr x
  rw [mixed,abs_mul,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h hf hr _) (inv_nonneg.mpr hr.le)

end QINilpotent.PaperI.Moving

module

public import QINilpotent.PaperI.ListTransfer.Weight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A compactly parametrised one-dimensional formula. Two integrations
of the fundamental theorem leave a Lipschitz kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open intervalIntegral

noncomputable def segmentMeasure (B : ℝ) : Measure (Icc (-B) B) := volume.comap Subtype.val

instance segmentFinite (B : ℝ) : IsFiniteMeasure (segmentMeasure B) where
  measure_univ_lt_top := by
    rw [segmentMeasure,comap_subtypeVal_apply measurableSet_Icc,image_univ,Subtype.range_val,
      Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

theorem ramp_formula {f g h : ℝ → ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (h t) t) (ch : Continuous h)
    {B x : ℝ} (hx : x ∈ Icc (-B) B) (a : f (-B) = 0) (b : g (-B) = 0) :
    f x = ∫ t : Icc (-B) B, max (x-t.val) 0 * h t.val ∂segmentMeasure B := by
  let F := fun t => max (x-t) 0 * h t
  have ct : Continuous F := ((continuous_const.sub continuous_id).sup continuous_const).mul ch
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have left : ∫ t in (-B)..x, F t = f x := by
    have d := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := -B) (b := x)
      (u := fun t : ℝ => x-t) (v := g) (u' := fun _ => -1) (v' := h)
      (continuous_const.sub continuous_id).continuousOn cg.continuousOn
      (fun t _ => (hasDerivAt_id' t).const_sub x) (fun t _ => dg t)
      (continuous_const.intervalIntegrable _ _) (ch.intervalIntegrable _ _)
    have z := integral_eq_sub_of_hasDerivAt (a := -B) (b := x)
      (fun t _ => df t) (cg.intervalIntegrable _ _)
    refine (integral_congr ?_).trans (d.trans ?_)
    · intro t ht
      rw [uIcc_of_le hx.1] at ht
      simp only [F,max_eq_left (sub_nonneg.mpr ht.2)]
    simp only [sub_self,zero_mul,b,mul_zero,sub_zero,neg_one_mul,intervalIntegral.integral_neg,z,a,zero_sub,neg_neg]
  have right : ∫ t in x..B, F t = 0 := by
    apply (integral_congr _).trans intervalIntegral.integral_zero
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    simp only [F,max_eq_right (sub_nonpos.mpr ht.1),zero_mul]
  change f x = ∫ t : Icc (-B) B, F t.val ∂volume.comap Subtype.val
  rw [integral_subtype_comap measurableSet_Icc F,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hx.1.trans hx.2),
    ← integral_add_adjacent_intervals (ct.intervalIntegrable (-B) x)
      (ct.intervalIntegrable x B),left,right,add_zero]

end QINilpotent.PaperI.Transfer

module

public import QINilpotent.PaperI.CubicLimit.Lift

/-! A strict power saving gives a zero limit at the cubic scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : I → ℝ} {w : ℕ → I} {ε C : ℝ}
    (hε : 0 < ε) (hC : 1 ≤ C) (hw : ∀ n, a (w n) ≤ C * radius n)

include hε hC hw

theorem scalar_saving {f : I → Ω → ℝ} (h : WithPower μ a (3-ε) f) :
    MomentLimit μ atTop (fun n ω => dy n ^ 3 • f (w n) ω) 0 := by
  obtain ⟨K,hK,k⟩ := h.estimate
  have hc : 0 < C := by linarith
  refine MomentLimit.zero_iff.mpr ⟨Eventually.of_forall fun n p ht =>
    (h.all (w n) p ht).const_smul (dy n ^ 3),fun p _ ht => ?_⟩
  let q := max 2 p
  have hq : q ≠ ∞ := ne_of_lt (max_lt (by simp) (lt_top_iff_ne_top.mpr ht))
  have t := ((tendsto_rpow_neg_atTop hε).comp radius_large).const_mul (K q * C^(3-ε))
  rw [mul_zero] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ t
  filter_upwards [radius_large.eventually (eventually_ge_atTop 1)] with n hn
  have hr := radius_pos n
  have hk := k _ _ (one_le_mul_of_one_le_of_one_le hC hn) (hw n) q (le_max_left _ _) hq
  rw [lp_scalar,abs_of_pos (pow_pos (dy_pos _) _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Scaling.mono (le_max_right _ _) (h.all _ _ hq)).trans hk) (pow_pos (dy_pos _) _).le) ?_
  rw [Real.mul_rpow hc.le hr.le,Real.rpow_sub hr,dy,inv_pow,
    Function.comp_apply,Real.rpow_neg hr.le]
  norm_num
  apply le_of_eq
  field_simp

end QINilpotent.PaperI.Geometry

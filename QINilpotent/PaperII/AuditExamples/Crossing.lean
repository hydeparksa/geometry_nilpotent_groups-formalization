module

public import QINilpotent.PaperII.AuditExamples.Shear

/-! A horizontal segment which crosses the gluing hyperplane breaks into two horizontal segments. Their images have combined length at most the larger of the two linear bounds times the original length. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {f : Engel → ℝ} (p : Probe (e single) (incl ℝ) f) (a : ℝ)

theorem split_hor (r : ℝ) (v : Plane) : hor (r • v) * hor ((1-r) • v) = hor v := by
  rw [hor,hor,hor,map_smul (incl ℝ),map_smul (incl ℝ),← ExpChart.line,add_sub_cancel,one_smul]

theorem back (g : Engel) (v : Plane) : g * hor v * hor (-v) = g := by
  rw [hor,hor,map_neg,ExpChart.neg,mul_inv_cancel_right]

include p

theorem skew_line (g : Engel) (v : Plane) :
    |f (skewMap a (g * hor v)) - f (skewMap a g)| ≤ (1+|a|) * ‖v‖ := by
  rw [skew_mul,skew_hor]
  exact (p.line _ _).trans (skew_norm a v)

theorem crossing (g : Engel) (v : Plane) (l : axis g ≤ 0) (u : 0 < axis (g * hor v)) :
    |f (shear a (g * hor v)) - f (shear a g)| ≤ (1+|a|) * ‖v‖ := by
  have b := u
  rw [axis_hor] at b
  have pos : 0 < v.1 := by linarith
  let r := -axis g/v.1
  have hr : 0 ≤ r := div_nonneg (neg_nonneg.mpr l) pos.le
  have t : r ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  let k := g * hor (r • v)
  have z : axis k = 0 := by
    rw [show k = _ from rfl,axis_hor,Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ pos.ne',
      add_neg_cancel]
  have e : k * hor ((1-r) • v) = g * hor v := by
    rw [show k = _ from rfl,mul_assoc,split_hor]
  have d := skew_line p a k ((1-r) • v)
  rw [e,skew_fixed a z,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t)] at d
  have s : |f k - f g| ≤ r * ‖v‖ := by
    simpa only [k,hor,norm_smul,Real.norm_of_nonneg hr] using p.line g (r • v)
  rw [shear,shear,ite_eq_left l,ite_eq_right u.not_ge]
  exact (abs_sub_le _ (f k) _).trans ((add_le_add d s).trans
    (by nlinarith [mul_nonneg (abs_nonneg a) (mul_nonneg hr (norm_nonneg v))]))

end QINilpotent.PaperII.Audit.Examples

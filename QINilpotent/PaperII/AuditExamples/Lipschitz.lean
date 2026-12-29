module

public import QINilpotent.PaperII.AuditExamples.Crossing

/-! The estimate on horizontal segments gives a bilipschitz self-map in the intrinsic horizontal distance, with inverse the shear of the opposite parameter. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {f : Engel → ℝ} (p : Probe (e single) (incl ℝ) f) (a : ℝ)

include p in
theorem line_bound (g : Engel) (v : Plane) :
    |f (shear a (g * hor v)) - f (shear a g)| ≤ (1+|a|) * ‖v‖ := by
  rcases le_or_gt (axis g) 0 with l|l <;> rcases le_or_gt (axis (g * hor v)) 0 with u|u
  · rw [shear,shear,ite_eq_left l,ite_eq_left u]
    exact (p.line g v).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
  · exact crossing p a g v l u
  · simpa only [back,norm_neg,abs_sub_comm] using
      crossing p a (g * hor v) (-v) u (by rwa [back])
  · rw [shear,shear,ite_eq_right l.not_ge,ite_eq_right u.not_ge]
    exact skew_line p a g v

theorem shear_distance (x y : Engel) :
    separation (e single) (incl ℝ) (shear a x) (shear a y) ≤
      (1+|a|) * separation (e single) (incl ℝ) x y := by
  have pos : 0 < 1+|a| := by positivity
  apply separation_le (mul_nonneg pos.le (separation_nonneg _ _ _ _))
  intro u hu
  let f (z : Engel) := (1+|a|)⁻¹ * u (shear a z)
  have h : Probe (e single) (incl ℝ) f := by
    refine ⟨continuous_const.mul (hu.cont.comp (shear_continuous a)),?_⟩
    intro g v
    unfold f
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    exact line_bound hu a g v
  have d := engel_layers.bound h x y
  unfold f at d
  rwa [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos] at d

noncomputable def shearEquiv (a : ℝ) : Engel ≃ Engel where
  toFun := shear a
  invFun := shear (-a)
  left_inv := shear_inverse a
  right_inv g := by simpa only [neg_neg] using shear_inverse (-a) g

theorem shear_bilipschitz : bilipschitz (e single) (incl ℝ) (shear a) := by
  let _ := engel_layers.metric
  have := engel_layers.isometric
  refine bilipschitz_of_inverse engel_layers.stratified
    (B := shearEquiv a) (K := ⟨1+|a|,by positivity⟩) (J := ⟨1+|-a|,by positivity⟩) ?_ ?_
  · exact LipschitzWith.of_dist_le_mul (shear_distance a)
  exact LipschitzWith.of_dist_le_mul (shear_distance (-a))

end QINilpotent.PaperII.Audit.Examples

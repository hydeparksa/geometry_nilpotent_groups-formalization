module

public import QINilpotent.PaperI.ConeLines.Affine

/-! Blowing down two parallel lines eliminates the change of base. The slopes agree without a uniform bound on the displacement between the lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K : ℝ≥0}

omit [IsTopologicalGroup G] in
theorem shrink (D : Dilations G) (x : G) : Tendsto (fun r => (D.δ r).symm x) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (dist x 1)
  rw [zero_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r p
  apply mul_left_cancel₀ p.ne'
  rw [mul_inv_cancel_left₀ p.ne']
  rw [← D.scale p,map_one,MulEquiv.apply_symm_apply]

theorem line_constant {f : G → ℝ} (hf : LipschitzWith K f) (a : G)
    (h : ∀ r : ℝ, 0 < r → ∀ x, f (x * D.δ r a) - f x = r • (f (x * a) - f x))
    (z : ∀ r : ℝ, 0 < r → f (D.δ r a) = 0) (x : G) : f (x * a) = f x := by
  have m := (((shrink D x).mul_const a).dist (tendsto_const_nhds (x := a))).const_mul (K : ℝ)
  rw [one_mul,dist_self,mul_zero] at m
  have u := m.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const ‖f x‖)
  rw [zero_mul,add_zero] at u
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto u
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r p
  apply (mul_le_mul_iff_right₀ p).mp
  rw [← Real.norm_of_nonneg p.le,← norm_smul,← h r p]
  rw [Real.norm_of_nonneg p.le,mul_add,mul_inv_cancel_left₀ p.ne',mul_left_comm r (K : ℝ),
    ← D.scale p,map_mul,MulEquiv.apply_symm_apply]
  have b := hf.dist_le_mul (x * D.δ r a) (D.δ r a)
  rw [z r p,dist_zero_right] at b
  exact (norm_sub_le _ _).trans (add_le_add_left b _)

end QINilpotent.PaperI.Cones

module

public import QINilpotent.PaperI.ExampleEngel.Points

/-! On each compact set the rebased maps are eventually equal to the corresponding homomorphism, so convergence holds in every smooth order. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Geometry Twist Metric

theorem on_compacts (b : Bool) {K : Set G} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ g ∈ K, rebased (F Real.pi) (base b n) g = point b g := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn G.continuous_v.continuousOn
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (plateau b)
  have he : Tendsto (fun n => (R n)⁻¹ * B) atTop (𝓝 0) := by
    simpa [R] using (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<4)).inv_tendsto_atTop.mul_const B
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
  intro g hg
  have hc : F Real.pi (base b n) = point b (base b n) := hh (mem_ball_self hδ) n _
    (inv_smul_smul₀ (R_pos n).ne' _)
  have hv : (R n)⁻¹ • (base b n * g).v ∈ ball (c b) δ := by
    change (R n)⁻¹ • (R n • c b + g.v) ∈ ball (c b) δ
    rw [smul_add,inv_smul_smul₀ (R_pos n).ne',mem_ball,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (R_pos n).le)]
    exact (mul_le_mul_of_nonneg_left (hB g hg) (inv_nonneg.mpr (R_pos n).le)).trans_lt hn
  rw [rebased,hc,hh hv n _ rfl,map_mul,inv_mul_cancel_left]

theorem member (b : Bool) : ⇑(point b) ∈ closure (range (rebased (F Real.pi))) := by
  have ht : Tendsto (fun n => rebased (F Real.pi) (base b n)) atTop (𝓝 ⇑(point b)) := by
    rw [tendsto_pi_nhds]
    intro x
    exact tendsto_const_nhds.congr' ((on_compacts b (isCompact_singleton (x := x))).mono
      fun n hn => (hn x (mem_singleton x)).symm)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨_,rfl⟩)

end QINilpotent.PaperI.Examples.Engel

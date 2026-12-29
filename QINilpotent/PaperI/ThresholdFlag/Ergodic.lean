module

public import QINilpotent.PaperI.ThresholdFlag.Density

/-! Strong decay of flow averages on each summand, first on slopes and then by density. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
namespace Frequency
variable {x y : E} {r t : ℝ} {M : Space S}

theorem radius_pos (j : ℕ) : 0 < radius j := zero_lt_one.trans_le (radius_one j)

theorem radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun j => le_max_right (1:ℝ) j) tendsto_natCast_atTop_atTop

theorem on_slopes (hx : x ∈ slopes e S Y) :
    Tendsto (fun j => mean hS e Y (radius j) x) atTop (𝓝 0) := by
  obtain ⟨y,d⟩ := hx
  refine squeeze_zero_norm (a := fun j => (2 * ‖y‖) / (2 * radius j)) (fun j => ?_)
    (tendsto_const_nhds.div_atTop (radius_tendsto.const_mul_atTop (by norm_num)))
  have hj := radius_pos j
  rw [mean_apply,inc_primitive hS d,inc_primitive hS d,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by rw [S.norm,S.norm,two_mul])

theorem ergodic (free : ∀ x ∈ M.W, (∀ t : ℝ, S.T (e.exp (t • Y)) x = x) → x = 0)
    (hx : x ∈ M.W) : Tendsto (fun j => mean hS e Y (radius j) x) atTop (𝓝 0) := by
  have hc : x ∈ closure (↑(slopes e S Y) : Set E) := dense hS free hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hc _ (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (on_slopes hS hy) _ (half_pos hε)] with j hj
  rw [dist_zero_right] at hj ⊢
  rw [dist_eq_norm] at hd
  refine (norm_le_norm_sub_add _ (mean hS e Y (radius j) y)).trans_lt ?_
  rw [← map_sub]
  exact (add_lt_add ((mean_bound hS (radius_pos j)).trans_lt hd) hj).trans_eq
    (add_halves ε)

end Frequency

end Threshold

end QINilpotent.PaperI

module

public import QINilpotent.PaperII.Shared.Blowup

/-! Local Lipschitz bounds for the rescaled maps. The constants for
moving arguments use one neighbourhood of the base point. Compact
families of base points and arguments give uniform bounds for all
scales at most one. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    {F : G → G} {x : G} {K : ℝ≥0} {D : Dilations G}

theorem dist_zoom (D : Dilations G) (x y : G) {r : ℝ} (hr : 0 < r) :
    dist (x * D.δ r y) x = r * dist y 1 := by
  simpa only [map_one,mul_one] using (dist_mul_left x (D.δ r y) (D.δ r 1)).trans
    (D.scale hr y 1)

theorem zoom_tendsto {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → G} {y : G}
    (D : Dilations G) (x : G) (hr : Tendsto r l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 y)) :
    Tendsto (fun j => x * D.δ (r j) (w j)) l (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (hr.mono_right nhdsWithin_le_nhds).mul (hw.dist (tendsto_const_nhds (x := 1)))
  rw [zero_mul] at h
  exact h.congr' ((hr.eventually self_mem_nhdsWithin).mono fun j hj => (dist_zoom D x (w j) hj).symm)

theorem rescale_dist {r : ℝ} (hr : 0 < r) {U : Set G} (hf : LipschitzOnWith K F U)
    {u v : G} (hu : x * D.δ r u ∈ U) (hv : x * D.δ r v ∈ U) :
    dist (rescale D F x r u) (rescale D F x r v) ≤ (K : ℝ) * dist u v := by
  rw [← mul_le_mul_iff_right₀ hr, ← D.scale hr, mul_left_comm r, ← D.scale hr]
  simp only [rescale, MulEquiv.apply_symm_apply, dist_mul_left]
  simpa only [dist_mul_left] using hf.dist_le_mul _ hu _ hv

theorem rescale_variable_local {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → G} {y : G}
    {a : G} (hf : LocallyLipschitz F) (hr : Tendsto r l (𝓝[>] 0))
    (lim : Tendsto (fun j => rescale D F x (r j) y) l (𝓝 a)) (hw : Tendsto w l (𝓝 y)) :
    Tendsto (fun j => rescale D F x (r j) (w j)) l (𝓝 a) := by
  obtain ⟨K,U,hU,lip⟩ := hf x
  apply tendsto_of_tendsto_of_dist lim
  have small := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul (K : ℝ)
  rw [mul_zero] at small
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [hr.eventually self_mem_nhdsWithin,(zoom_tendsto D x hr hw) hU,
    (zoom_tendsto D x hr (tendsto_const_nhds (x := y))) hU] with j hj hu hv
  rw [dist_comm]
  exact rescale_dist hj lip hu hv

variable [IsTopologicalGroup G] [LocallyCompactSpace G] (D)

theorem compact_rescale_bound (hf : LocallyLipschitz F) {U S : Set G} (hu : IsCompact U)
    (hs : IsCompact S) :
    ∃ B : ℝ, ∀ x ∈ U, ∀ r : ℝ, 0 < r → r ≤ 1 →
      MapsTo (rescale D F x r) S (closedBall 1 B) := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall 1
  let V := (fun p : G × G => p.1 * p.2) '' (U ×ˢ closedBall 1 (max 0 R))
  have hv : IsCompact V := (hu.prod (compact_ball_one D _)).image
    (continuous_fst.mul continuous_snd)
  obtain ⟨K,lip⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hv
  refine ⟨K * R,fun x hx r hr h₁ y hy => ?_⟩
  have dx : x * D.δ r 1 ∈ V := ⟨(x,D.δ r 1),⟨hx,by simp [mem_closedBall]⟩,rfl⟩
  have dy : x * D.δ r y ∈ V := by
    refine ⟨(x,D.δ r y),⟨hx,?_⟩,rfl⟩
    rw [mem_closedBall,← map_one (D.δ r),D.scale hr]
    exact (mul_le_of_le_one_left dist_nonneg h₁).trans
      ((mem_closedBall.mp (hR hy)).trans (le_max_right _ _))
  have b := rescale_dist hr lip dy dx
  rw [rescale_one] at b
  exact mem_closedBall.mpr (b.trans (mul_le_mul_of_nonneg_left
    (mem_closedBall.mp (hR hy)) K.coe_nonneg))

end QINilpotent.PaperII

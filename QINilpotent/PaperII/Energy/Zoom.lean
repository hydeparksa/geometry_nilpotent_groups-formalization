module

public import QINilpotent.PaperII.Energy.Restrictions

/-! Dilation of the source and target by the same factor preserves
the Pansu differential at corresponding points, even at exceptional
points where the field is defined to be zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    {B : G ≃ G} {K J : ℝ≥0} {r s : ℝ}

def zoom (D : Dilations G) (B : G ≃ G) (r : ℝ) :=
  (D.δ r).toEquiv.trans (B.trans (D.δ r).symm.toEquiv)

omit [IsTopologicalGroup G] in
theorem zoom_apply (D : Dilations G) (B : G ≃ G) (r : ℝ) (x : G) :
    zoom D B r x = (D.δ r).symm (B (D.δ r x)) := rfl

omit [IsTopologicalGroup G] in
theorem zoom_lip (D : Dilations G) (hf : LipschitzWith K B) (hr : 0 < r) :
    LipschitzWith K (zoom D B r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [← mul_le_mul_iff_right₀ hr, ← D.scale hr, mul_left_comm r, ← D.scale hr]
  simp only [zoom_apply,MulEquiv.apply_symm_apply]
  exact hf.dist_le_mul _ _

theorem zoom_offset (B : G ≃ G) (hr : 0 < r) (x : G) :
    H.offset (zoom D B r) x = r⁻¹ • H.offset B (D.δ r x) := by
  rw [Stratified.offset,zoom_apply,H.generates.symm hr,H.horizontal.scale (inv_pos.mpr hr),
    Stratified.offset,H.horizontal.scale hr,smul_sub,inv_smul_smul₀ hr.ne']

include H in
theorem zoom_zoom (B : G ≃ G) (hr : 0 < r) (hs : 0 < s) :
    zoom D (zoom D B r) s = zoom D B (r*s) := by
  ext x
  simp only [zoom_apply,H.generates.multiply hr hs]
  apply (D.δ (r*s)).injective
  rw [MulEquiv.apply_symm_apply,← H.generates.multiply hr hs]
  simp

include H in
theorem zoom_limit {x : G} {A : G → G} (hr : 0 < r)
    (h : limitAt D B (D.δ r x) A) : limitAt D (zoom D B r) x A := by
  intro u
  have t : Tendsto (fun s : ℝ => r*s) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have t₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using t₀.const_mul r
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hr hs
  apply ((h u).comp t).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change rescale D B (D.δ r x) (r*s) u = rescale D (zoom D B r) x s u
  apply (D.δ (r*s)).injective
  unfold rescale
  rw [MulEquiv.apply_symm_apply,← H.generates.multiply hr (show 0 < s from hs)]
  simp [zoom_apply,map_mul,← H.generates.multiply hr (show 0 < s from hs)]

include H in
theorem zoom_pansu (B : G ≃ G) (hr : 0 < r) (x : G) :
    pansu e D (zoom D B r) x = pansu e D B (D.δ r x) := by
  by_cases h : pansuAt D B (D.δ r x)
  · obtain ⟨A,h,c⟩ := h
    rw [(zoom_limit H hr h).pansu_eq c,h.pansu_eq c]
  have z : zoom D (zoom D B r) r⁻¹ = B := by
    rw [zoom_zoom H B hr (inv_pos.mpr hr),mul_inv_cancel₀ hr.ne']
    ext y
    rw [zoom_apply,delta_one H]
    exact (D.δ 1).symm_apply_eq.mpr (delta_one H _).symm
  have hh : ¬ pansuAt D (zoom D B r) x := by
    rintro ⟨A,ha,c⟩
    apply h
    refine ⟨A,?_,c⟩
    rw [← z]
    exact zoom_limit H (inv_pos.mpr hr) (by rwa [← H.generates.symm hr,MulEquiv.symm_apply_apply])
  rw [pansu_zero e h,pansu_zero e hh]

end QINilpotent.PaperII.Energy

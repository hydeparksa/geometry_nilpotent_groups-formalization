module

public import QINilpotent.PaperII.Differentiation.Slopes
public import QINilpotent.PaperII.Differentiation.LocalBounds

/-! Compactness for rescaled Lipschitz maps. We take cluster points
in the topology of pointwise convergence. The common Lipschitz bound
also gives convergence when the argument varies. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}
    {x : G} {F A : G → G} {K : ℝ≥0}

def tangentMap (D : Dilations G) (F : G → G) (x : G) (A : G → G) : Prop :=
  MapClusterPt A (𝓝[>] (0 : ℝ)) (rescale D F x)

theorem tangentMap.subfilter (h : tangentMap D F x A) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝[>] 0 ∧
      ∀ y, Tendsto (fun r => rescale D F x r y) l (𝓝 (A y)) := by
  obtain ⟨U,le,lim⟩ := mapClusterPt_iff_ultrafilter.mp h
  exact ⟨U,inferInstance,le,tendsto_pi_nhds.mp lim⟩

theorem tangentMap.one (h : tangentMap D F x A) : A 1 = 1 := by
  obtain ⟨l,hl,_,lim⟩ := h.subfilter
  have t := lim 1
  simp only [rescale_one] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem fills.frequently {S : Set G} (h : fills D S x) {l : Filter ℝ} [l.NeBot]
    (le : l ≤ 𝓝[>] 0) (y : G) :
    ∃ᶠ p in l ×ˢ 𝓝 y, x * D.δ p.1 p.2 ∈ S := by
  intro bad
  obtain ⟨A,hA,B,hB,avoid⟩ := eventually_prod_iff.mp bad
  obtain ⟨r,hr,z,hz,hg⟩ := (hA.and ((h y {z | B z} hB).filter_mono le)).exists
  exact avoid hr hz hg

variable [IsIsometricSMul G G]

theorem tangentMap.lip_of_nhds (h : tangentMap D F x A) {S : Set G} (hs : S ∈ 𝓝 x)
    (hf : LipschitzOnWith K F S) :
    LipschitzWith K A := by
  obtain ⟨l,hl,le,lim⟩ := h.subfilter
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply le_of_tendsto ((lim u).dist (lim v))
  have tr : Tendsto id l (𝓝[>] (0 : ℝ)) := tendsto_id.mono_right le
  filter_upwards [le self_mem_nhdsWithin,(zoom_tendsto D x tr (tendsto_const_nhds (x := u))) hs,
    (zoom_tendsto D x tr (tendsto_const_nhds (x := v))) hs] with r hr hu hv
  exact rescale_dist hr hf hu hv

theorem tangentMap.lip (h : tangentMap D F x A) (hf : LipschitzWith K F) :
    LipschitzWith K A :=
  h.lip_of_nhds univ_mem hf.lipschitzOnWith

theorem tangentMap.exists_lip (h : tangentMap D F x A) (hf : LocallyLipschitz F) :
    ∃ B, LipschitzWith B A := by
  obtain ⟨B,U,hU,l⟩ := hf x
  exact ⟨B,h.lip_of_nhds hU l⟩

theorem rescale_variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {w : ι → G} {y : G}
    (hf : LipschitzWith K F) (hr : ∀ᶠ j in l, 0 < r j)
    (lim : Tendsto (fun j => rescale D F x (r j) y) l (𝓝 (A y))) (hw : Tendsto w l (𝓝 y)) :
    Tendsto (fun j => rescale D F x (r j) (w j)) l (𝓝 (A y)) := by
  apply tendsto_of_tendsto_of_dist lim
  have small := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul (K : ℝ)
  rw [mul_zero] at small
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [hr] with j hj
  rw [dist_comm]
  exact (rescale_lip D hf x hj).dist_le_mul _ _

omit [IsIsometricSMul G G] in
theorem limitAt.tangent (h : limitAt D F x A) : tangentMap D F x A :=
  (show Tendsto (rescale D F x) (𝓝[>] 0) (𝓝 A) from tendsto_pi_nhds.mpr h).mapClusterPt

theorem limitAt.locally_uniform (h : limitAt D F x A) (hf : LocallyLipschitz F) :
    TendstoLocallyUniformly (rescale D F x) A (𝓝[>] 0) := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro y
  obtain ⟨_,lip⟩ := h.tangent.exists_lip hf
  have l := (lip.continuous.tendsto y).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 y))
  exact (l.prodMk_nhds (rescale_variable_local hf tendsto_fst ((h y).comp tendsto_fst)
    tendsto_snd)).mono_right (nhds_le_uniformity _)

variable [LocallyCompactSpace G] [IsTopologicalGroup G] (D F x)

theorem compact_rescalings (hf : LocallyLipschitz F) :
    ∃ S : Set (G → G), IsCompact S ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), rescale D F x r ∈ S := by
  choose B hB using fun y : G => compact_rescale_bound D hf
    (isCompact_singleton (x := x)) (isCompact_singleton (x := y))
  refine ⟨_,isCompact_univ_pi (fun y : G => compact_ball_one D (B y)),?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  intro y _
  exact hB y x rfl r hr.1 hr.2.le rfl

theorem tangent_exists (hf : LocallyLipschitz F) : ∃ A, tangentMap D F x A := by
  obtain ⟨S,hc,hs⟩ := compact_rescalings D x F hf
  obtain ⟨A,_,hA⟩ := hc.exists_mapClusterPt (u := rescale D F x) (f := 𝓝[>] 0) (le_principal_iff.mpr hs)
  exact ⟨A,hA⟩

theorem converges_of_unique (hf : LocallyLipschitz F)
    (h : ∀ B, tangentMap D F x B → B = A) : limitAt D F x A := by
  obtain ⟨S,hc,hs⟩ := compact_rescalings D x F hf
  exact tendsto_pi_nhds.mp (hc.tendsto_nhds_of_unique_mapClusterPt hs (fun B _ => h B))

end QINilpotent.PaperII

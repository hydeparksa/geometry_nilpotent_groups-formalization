module

public import QINilpotent.PaperI.SpatialFourth.Extend

/-! Strong continuity on fourth moments follows from strong continuity in the second moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
namespace Spatial
variable (T : Spatial S)
variable [IsProbabilityMeasure μ] [TopologicalSpace G] (strong : S.Strong)

include strong

theorem pull_one (x : Fourth μ) (hx : HasMoments μ ⇑x) :
    Tendsto (fun g => T.pull g x) (𝓝 1) (𝓝 x) := by
  have hh := T.continuous_at_one strong (x := embed x) (hx.congr (embed_ae x).symm)
    (show Tendsto (fun g : G => g) (𝓝 1) (𝓝 1) from tendsto_id)
  have hs : Approaches μ (𝓝 1) (fun g => ⇑(T.pull g x)) ⇑x := by
    refine hh.congr (Eventually.of_forall fun g => ?_) (embed_ae _)
    rw [T.pull_embed]
    exact embed_ae _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (hs.dist (p := 4) (by norm_num) (by norm_num)).congr'
  exact Eventually.of_forall fun g =>
    ((Lp.norm_def (T.pull g x - x)).trans (lp_ae _ (Lp.coeFn_sub _ _))).symm

variable [IsTopologicalGroup G]

theorem pull_continuous (x : Fourth μ) : Continuous (fun g => T.pull g x) := by
  apply T.continuous_of_all _ x
  intro y hy
  apply continuous_iff_continuousAt.mpr
  intro g
  have ht : Tendsto (fun k => g⁻¹*k) (𝓝 g) (𝓝 1) := by
    have hc : Continuous (fun k => g⁻¹*k) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto g
  have hh := (T.pull g).continuous.continuousAt.tendsto.comp ((T.pull_one strong y hy).comp ht)
  apply hh.congr'
  refine Eventually.of_forall fun k => ?_
  change T.pullHom g (T.pullHom (g⁻¹*k) y) = T.pullHom k y
  change (T.pullHom g * T.pullHom (g⁻¹*k)) y = _
  rw [← map_mul,mul_inv_cancel_left]

noncomputable def fourthAction (strong : S.Strong) : FourthAction S where
  T := T.pullHom
  strong := T.pull_continuous strong
  lift := T.pull_embed
  prod := T.pull_times

end Spatial

end QINilpotent.PaperI.Scaling

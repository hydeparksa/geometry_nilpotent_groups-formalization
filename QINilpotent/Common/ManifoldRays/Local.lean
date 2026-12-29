module

public import QINilpotent.Common.ManifoldRays.Branch
public import Mathlib.Topology.IsLocalHomeomorph

/-! The continued map is locally a diffeomorphism and has open image. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
variable {x : F} {f h : F → G} {u : F → E}
variable {o : Origin E G}
variable {F₀ : E → G} {y z : E}

namespace Rays
variable (a : Rays o F₀) (d : Frame o)
include a
variable [FiniteDimensional ℝ E]
include d

theorem open_map : IsOpenMap F₀ := by
  refine isOpenMap_iff_nhds_le.mpr fun x s h => ?_
  obtain ⟨r,e,c,_,j⟩ := a.branch d x
  have t := c.self_of_nhds.continuousAt.tendsto
  rw [e] at t
  filter_upwards [t h,j] with g m b
  exact b ▸ (show F₀ (r g) ∈ s from m)

theorem local_homeo : IsLocalHomeomorph F₀ := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro v
  obtain ⟨r,_,_,l,_⟩ := a.branch d v
  obtain ⟨U,h,m,b⟩ := _root_.mem_nhds_iff.mp l
  refine ⟨U,m.mem_nhds b,.of_continuous_injective_isOpenMap
    (a.smooth.continuous.comp continuous_subtypeVal) (injOn_iff_injective.mp ?_)
    ((a.open_map d).domRestrict m)⟩
  exact (show Set.LeftInvOn r F₀ U from fun _ p => h p).injOn

theorem inverse_smooth (J : G → E) (l : Function.LeftInverse J F₀)
    (r : Function.RightInverse J F₀) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ J := by
  intro g
  obtain ⟨u,_,m,_,b⟩ := a.branch d (J g)
  rw [r] at m b
  apply m.self_of_nhds.congr_of_eventuallyEq
  filter_upwards [b] with w h
  exact (congrArg J h.symm).trans (l _)

end Rays

end QINilpotent.SmoothExp

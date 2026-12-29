module

public import QINilpotent.Common.LocalOneParameter.Coordinates

/-! Two maps intertwining doubling with squaring agree if their derivatives agree at zero. More generally the derivative gives their exact change of coordinates. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {f : E → G}
    {o : Origin E G} {g : E → G} {A : E →L[ℝ] E}

namespace Origin.Based

theorem compare [FiniteDimensional ℝ E] (a : o.Based f 0 (ContinuousLinearMap.id ℝ E))
    (b : o.Based g 0 A) (sq : ∀ z, f ((2:ℝ) • z) = f z * f z)
    (sg : ∀ z, g ((2:ℝ) • z) = g z * g z) (x : E) : f (A x) = g x := by
  obtain ⟨u,uz,du,k,s,hs,inj⟩ := a.coordinates b
  have t : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [uz] using du.continuousAt.tendsto
  have q : Tendsto (fun z : E => (2:ℝ) • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (show Tendsto (fun z : E => z) (𝓝 0) (𝓝 0) from tendsto_id).const_smul (2:ℝ)
  have he : ∀ᶠ z in 𝓝 0, u ((2:ℝ) • z) = (2:ℝ) • u z := by
    filter_upwards [k,q.eventually k,(t.comp q).eventually hs,(q.comp t).eventually hs]
      with z h h' hu hv
    apply inj hu hv
    dsimp only [Function.comp_apply]
    rw [sq,h',sg,h]
  have hs' (z : E) : f (A ((2:ℝ) • z)) = f (A z) * f (A z) := by
    rw [map_smul,sq]
  apply congrFun (Dyadic.unique (f := fun z => f (A z)) hs' sg _) x
  filter_upwards [k,Dyadic.linear_germ uz du he] with z h j
  exact j ▸ h

end Origin.Based

end QINilpotent.SmoothExp

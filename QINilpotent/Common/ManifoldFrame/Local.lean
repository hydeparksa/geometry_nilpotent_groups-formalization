module

public import QINilpotent.Common.ManifoldFrame.Inverse

/-! A smooth local inverse to the logarithm takes doubling to the square. -/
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

namespace Frame
variable (d : Frame o)
variable [FiniteDimensional ℝ E]

include d in
theorem local_exp :
    ∃ f : E → G, o.Based f 0 (ContinuousLinearMap.id ℝ E) ∧
      (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f z) ∧
      (∀ᶠ z in 𝓝 0, f ((2:ℝ) • z) = f z * f z) := by
  obtain ⟨L,h,a,_,s,c⟩ := d.logarithm
  obtain ⟨p,b,r,m,l,u⟩ := inverse_germ (A := ContinuousLinearEquiv.refl ℝ E) s a
  rw [h] at b r m u
  have t := r.continuousAt.tendsto
  rw [b] at t
  have w : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun v => o.point (p v)) z := by
    filter_upwards [t.eventually o.backward,m] with z v f
    exact v.comp z f.contMDiffAt
  refine ⟨fun z => o.point (p z),⟨by rw [b,o.zero],w.self_of_nhds,
    r.congr_of_eventuallyEq (t.eventually o.right)⟩,w,?_⟩
  have k := o.square_smooth.continuousAt.tendsto
  rw [o.square_zero] at k
  filter_upwards [t.eventually c,u,(k.comp t).eventually l,t.eventually o.square_germ] with z v e j g
  change p (L (o.square (p z))) = o.square (p z) at j
  rw [v,e] at j
  rw [j,g.2]

end Frame

end QINilpotent.SmoothExp

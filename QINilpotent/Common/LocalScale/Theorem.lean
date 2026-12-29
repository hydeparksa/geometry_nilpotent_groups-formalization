module

public import QINilpotent.Common.LocalScale.Primitive

/-! Local linearisation of a dilation in its smooth coframe. A smooth germ of the map at zero suffices and only the coframe needs to be smooth throughout a neighbourhood. -/
@[expose] public section
namespace QINilpotent.LocalScale
open Module Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : E → E →L[ℝ] E}
    [FiniteDimensional ℝ E]
    (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (df : HasFDerivAt f ((2 : ℝ) • ContinuousLinearMap.id ℝ E) 0)
    (K0 : K 0 = ContinuousLinearMap.id ℝ E)
    (reg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ K z)
    (scale : ∀ᶠ z in 𝓝 0, (K (f z)).comp (fderiv ℝ f z) = (2:ℝ) • K z)
include f0 sm df K0 reg scale

theorem linearise_normalised :
    ∃ L : E → E, L 0 = 0 ∧ HasFDerivAt L (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ᶠ z in 𝓝 0, HasFDerivAt L (K z) z) ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ L z) ∧
      (∀ᶠ z in 𝓝 0, L (f z) = (2:ℝ) • L z) := by
  obtain ⟨L,zero,der⟩ := primitive reg (closed f0 sm df reg scale)
  exact ⟨L,zero,K0 ▸ der.self_of_nhds,der,smooth_primitive der reg,
    primitive_scale zero der f0 sm scale⟩

theorem linearise :
    ∃ L : E → E, L 0 = 0 ∧ (∀ᶠ z in 𝓝 0, HasFDerivAt L (K z) z) ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ L z) ∧ (∀ᶠ z in 𝓝 0, L (f z) = (2:ℝ) • L z) := by
  obtain ⟨L,h,_,t⟩ := linearise_normalised f0 sm df K0 reg scale
  exact ⟨L,h,t⟩

end QINilpotent.LocalScale

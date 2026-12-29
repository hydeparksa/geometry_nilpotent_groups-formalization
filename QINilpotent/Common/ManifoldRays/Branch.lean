module

public import QINilpotent.Common.ManifoldRays.Uniform

/-! Local logarithms of the continued map at arbitrary points of its image. -/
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

theorem branch (v : E) :
    ∃ r : G → E, r (F₀ v) = v ∧ (∀ᶠ g in 𝓝 (F₀ v), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r g) ∧
      (∀ᶠ w in 𝓝 v, r (F₀ w) = w) ∧ (∀ᶠ g in 𝓝 (F₀ v), F₀ (r g) = g) := by
  let c := fun g => (F₀ v)⁻¹ * g
  have b : c (F₀ v) = 1 := inv_mul_cancel _
  have s : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c := contMDiff_const.mul contMDiff_id
  have k := (s (F₀ v)).continuousAt.tendsto
  rw [b] at k
  have z : ∀ᶠ g in 𝓝 (F₀ v), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun w => o.coord (c w)) g :=
    (k.eventually o.forward).mono fun g h => h.comp g (s g)
  let f := fun w => o.coord (c (F₀ w))
  have m : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ f w :=
    ((a.smooth v).continuousAt.tendsto.eventually z).mono
      fun w h => (h.comp w (a.smooth w)).contDiffAt
  obtain ⟨A,t⟩ := a.invertible d v
  have u : HasFDerivAt f (A : E →L[ℝ] E) v := by
    rw [t]
    exact (o.based_vel (a.smooth v)).has
  obtain ⟨r,h,dr,q,l,j⟩ := inverse_germ m u
  have y : Tendsto (fun w => o.coord (c w)) (𝓝 (F₀ v)) (𝓝 (f v)) :=
    z.self_of_nhds.continuousAt
  refine ⟨fun w => r (o.coord (c w)),h,?_,l,?_⟩
  · filter_upwards [z,y.eventually q] with w p a
    exact a.contMDiffAt.comp w p
  have t := (a.smooth v).continuousAt.tendsto
  have r₀ := dr.continuousAt.tendsto
  rw [h] at r₀
  filter_upwards [y.eventually j,k.eventually o.left,
    (((k.comp t).comp r₀).comp y).eventually o.left] with w i e g
  have z₁ : o.coord (c (F₀ (r (o.coord (c w))))) = o.coord (c w) := i
  have z₂ := (g.symm.trans (congrArg o.point z₁)).trans e
  exact mul_left_cancel z₂

end Rays

end QINilpotent.SmoothExp

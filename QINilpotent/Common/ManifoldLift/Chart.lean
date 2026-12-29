module

public import QINilpotent.Common.ManifoldLift.Translation
public import QINilpotent.Common.LocalCover.Theorem
public import QINilpotent.Common.Exponential

/-! On a simply connected group the continued exponential is a global diffeomorphism. -/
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
variable [T2Space G] [IsTopologicalGroup G] [SimplyConnectedSpace G]

theorem bijective : Function.Bijective F₀ := by
  let _ := ChartedSpace.locallyPathConnectedSpace E G
  exact LocalCover.bijective a.zero a.neg (a.local_homeo d) (a.continuous_shift d)
    (shift_zero d F₀) (a.shift_mul d)

theorem chart :
    ∃ e : ExpChart G E, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm := by
  let B := Equiv.ofBijective F₀ (a.bijective d)
  have l : Function.LeftInverse B.symm F₀ := B.symm_apply_apply
  have r : Function.RightInverse B.symm F₀ := B.apply_symm_apply
  have t := a.inverse_smooth d B.symm l r
  let F : E ≃ₜ G := ⟨B,a.smooth.continuous,t.continuous⟩
  have s : ContDiff ℝ ∞ (fun z : E × E => B.symm (F₀ z.1 * F₀ z.2)) :=
    (t.comp ((a.smooth.comp contDiff_fst.contMDiff).mul
      (a.smooth.comp contDiff_snd.contMDiff))).contDiff
  exact ⟨⟨F,a.zero,a.line,(s.differentiable (by simp)) _⟩,a.smooth,t⟩

end Rays

end QINilpotent.SmoothExp

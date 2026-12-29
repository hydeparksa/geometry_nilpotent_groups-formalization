module

public import QINilpotent.Common.ManifoldLift.Local

/-! A primitive of the pulled back coframe starting at any prescribed preimage lifts the entire path. -/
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
variable {γ : ℝ → G} {w : ℝ → E} {t : ℝ}
variable [FiniteDimensional ℝ E]

theorem lift_near (s : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ)
    (b : ∀ t, HasDerivAt w (d.diff γ t 1) t) (h : F₀ (w t) = γ t) :
    ∀ᶠ u in 𝓝 t, F₀ (w u) = γ u := by
  obtain ⟨r,e,m,_,j⟩ := a.branch d (w t)
  rw [h] at e m j
  have p := (s t).continuousAt.tendsto
  have g : ∀ᶠ z in 𝓝 t, F₀ (r (γ z)) = γ z := p.eventually j
  have f : ∀ᶠ z in 𝓝 t, HasDerivAt (fun u => r (γ u)) (d.diff γ z 1) z := by
    filter_upwards [p.eventually m,g.eventually_nhds] with z l k
    exact a.branch_derivative d
      ((l.comp z (s z)).contDiffAt.differentiableAt (by simp)) k
  filter_upwards [g,agree_near (Eventually.of_forall b) f e.symm] with z k l
  exact (congrArg F₀ l).trans k

theorem lift [T2Space G] (s : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ)
    (b : ∀ t, HasDerivAt w (d.diff γ t 1) t) (h : F₀ (w 0) = γ 0) (t : ℝ) :
    F₀ (w t) = γ t := by
  let S := {u | F₀ (w u) = γ u}
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun s => (b s).continuousAt
  have c : IsClosed S := isClosed_eq (a.smooth.continuous.comp hw) s.continuous
  have r : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ m => a.lift_near d s b m
  have k := IsClopen.eq_univ (show IsClopen S from ⟨c,r⟩) ⟨0,h⟩
  exact (show t ∈ S by rw [k]; trivial)

end Rays

end QINilpotent.SmoothExp

module

public import QINilpotent.Common.ManifoldRays.Data
public import QINilpotent.Common.LocalOneParameter.Theorem

/-! Dyadic continuation makes the corrected differential the identity at every point. -/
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

namespace Frame
variable (d : Frame o)
include d

theorem rays [FiniteDimensional ℝ E] [T2Space G] [IsTopologicalGroup G] :
    ∃ F₀ : E → G, Rays o F₀ := by
  obtain ⟨f,a,s,t⟩ := d.local_exp
  obtain ⟨F₀,h,m,b⟩ := one_parameter o a s t
  exact ⟨F₀,a.congr h,m,b⟩

end Frame

namespace Rays
variable (a : Rays o F₀) (d : Frame o)
include a

theorem uniform (v : E) : d.diff F₀ v = ContinuousLinearMap.id ℝ E := by
  have b (n : ℕ) : d.diff F₀ (Dyadic.shrink n v) = d.diff F₀ v := by
    induction n with
    | zero => rw [Dyadic.shrink_zero]
    | succ n ih => rw [← a.scaled d,Dyadic.twice,ih]
  have h := (d.diff_smooth (a.smooth 0)).continuousAt.tendsto.comp (Dyadic.tends v)
  simp only [Function.comp_def,b,a.initial] at h
  exact tendsto_nhds_unique h tendsto_const_nhds |>.symm

theorem recover (v w : E) : d.mat (F₀ v) (o.vel F₀ v w) = w :=
  DFunLike.congr_fun (a.uniform d v) w

include d in
theorem invertible [FiniteDimensional ℝ E] (v : E) : (o.vel F₀ v).IsInvertible := by
  have inj : Function.Injective (o.vel F₀ v).toLinearMap :=
    Function.LeftInverse.injective (f := o.vel F₀ v) (g := d.mat (F₀ v)) (a.recover d v)
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv,
    rfl⟩

end Rays

end QINilpotent.SmoothExp

module

public import QINilpotent.Common.ManifoldFrame.Local
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A smooth system of one-parameter subgroups, with the identity as initial derivative. -/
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

structure Rays (o : Origin E G) (F₀ : E → G) : Prop where
  init : o.Based F₀ 0 (ContinuousLinearMap.id ℝ E)
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F₀
  line : ∀ (v : E) (s t : ℝ), F₀ ((s+t) • v) = F₀ (s • v) * F₀ (t • v)

namespace Rays
variable (a : Rays o F₀) (d : Frame o)
include a
omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem zero : F₀ 0 = 1 := a.init.one

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem neg (v : E) : F₀ (-v) = (F₀ v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [a.zero] using (a.line v (-1) 1).symm

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem square (v : E) : F₀ ((2:ℝ) • v) = F₀ v * F₀ v := by
  simpa only [one_add_one_eq_two,one_smul] using a.line v 1 1

theorem initial : d.diff F₀ 0 = ContinuousLinearMap.id ℝ E := by
  rw [Frame.diff,a.zero,d.mat_one,a.init.vel_eq]
  rfl

theorem scaled (v : E) : d.diff F₀ ((2:ℝ) • v) = d.diff F₀ v := by
  have b : HasFDerivAt (fun z : E => (2:ℝ) • z) ((2:ℝ) • ContinuousLinearMap.id ℝ E) v :=
    (hasFDerivAt_id v).const_smul (2:ℝ)
  have e := d.diff_comp (a.smooth ((2:ℝ) • v)) b.differentiableAt
  rw [show (fun z : E => F₀ ((2:ℝ) • z)) = fun z => F₀ z * F₀ z from funext a.square,
    d.diff_square (a.smooth v),b.fderiv] at e
  ext u
  have h := DFunLike.congr_fun e u
  change (2:ℝ) • d.diff F₀ v u = d.diff F₀ ((2:ℝ) • v) ((2:ℝ) • u) at h
  rw [map_smul] at h
  exact smul_right_injective E (by norm_num : (2:ℝ) ≠ 0) h.symm

end Rays

end QINilpotent.SmoothExp

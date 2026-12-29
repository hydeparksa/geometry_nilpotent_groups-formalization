module

public import QINilpotent.Common.ManifoldLift.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Translation of a lift by a line segment is given by an ordinary vector integral. -/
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

open MeasureTheory

noncomputable def shift (d : Frame o) (F₀ : E → G) (x y : E) :=
  x + ∫ s in (0:ℝ)..1, d.mat (F₀ x * F₀ (s • y)) y

omit a [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem shift_zero (F₀ : E → G) (x : E) : shift d F₀ x 0 = x := by simp [shift]

theorem continuous_shift [FiniteDimensional ℝ E] : Continuous (Function.uncurry (shift d F₀)) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let u := fun z : E × E => fun s : ℝ => d.mat (F₀ z.1 * F₀ (s • z.2)) z.2
  exact continuous_fst.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (show Continuous (Function.uncurry u) from a.regular d) 0 1)

theorem shift_mul [FiniteDimensional ℝ E] [T2Space G] (x y : E) :
    F₀ (shift d F₀ x y) = F₀ x * F₀ y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let u := fun s : ℝ => d.mat (F₀ x * F₀ (s • y)) y
  let w := fun t => x + ∫ s in (0:ℝ)..t, u s
  have b : Continuous u := (a.regular d).comp ((continuous_const (y := (x,y))).prodMk continuous_id)
  have f (t : ℝ) :
      HasDerivAt w (d.diff (fun s : ℝ => F₀ x * F₀ (s • y)) t 1) t := by
    rw [a.segment d]
    exact (intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable 0 t)
      b.aestronglyMeasurable.stronglyMeasurableAtFilter b.continuousAt).const_add x
  have l := a.lift d (a.path x y) f (by simp [w,a.zero]) 1
  rwa [one_smul] at l

end Rays

end QINilpotent.SmoothExp

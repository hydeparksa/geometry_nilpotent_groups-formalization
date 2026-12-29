module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! The skew part of a coframe derivative transforms by pullback. The second derivative of the base map drops out by symmetry. -/
@[expose] public section
namespace QINilpotent.LocalScale
open Module Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : E → E →L[ℝ] E}

noncomputable def skew (K : E → E →L[ℝ] E) (z x y : E) : E :=
  fderiv ℝ K z x y - fderiv ℝ K z y x

theorem skew_pullback {z : E} (sm : ContDiffAt ℝ 2 f z)
    (k : DifferentiableAt ℝ K z) (k' : DifferentiableAt ℝ K (f z))
    (scale : ∀ᶠ u in 𝓝 z, (K (f u)).comp (fderiv ℝ f u) = (2 : ℝ) • K u)
    (x y : E) :
    skew K (f z) (fderiv ℝ f z x) (fderiv ℝ f z y) = (2:ℝ) • skew K z x y := by
  have sm' : ContDiffAt ℝ 1 (fderiv ℝ f) z := sm.fderiv_right (by norm_num)
  have h := (k'.hasFDerivAt.comp z (sm.differentiableAt (by simp)).hasFDerivAt).clm_comp
    (sm'.differentiableAt (by simp)).hasFDerivAt
  have hs : (fun u => (K (f u)).comp (fderiv ℝ f u)) =ᶠ[𝓝 z] (2:ℝ) • K := scale
  have he := h.unique ((k.hasFDerivAt.const_smul (2:ℝ)).congr_of_eventuallyEq hs)
  have t (u v : E) : K (f z) (fderiv ℝ (fderiv ℝ f) z u v) +
      fderiv ℝ K (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) =
      (2:ℝ) • fderiv ℝ K z u v :=
    congrArg (fun l : E →L[ℝ] E →L[ℝ] E => l u v) he
  rw [skew,skew,smul_sub,← t,← t,sm.isSymmSndFDerivAt (by simp) x y,add_sub_add_left_eq_sub]

theorem eventually_skew (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (reg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ K z)
    (scale : ∀ᶠ z in 𝓝 0, (K (f z)).comp (fderiv ℝ f z) = (2:ℝ) • K z) :
    ∀ᶠ z in 𝓝 0, ∀ x y, skew K (f z) (fderiv ℝ f z x) (fderiv ℝ f z y) =
      (2:ℝ) • skew K z x y := by
  have sm' : ContDiffAt ℝ 2 f 0 := sm.of_le (by simp)
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using sm.continuousAt.tendsto
  filter_upwards [sm'.eventually (by simp),reg,tf.eventually reg,
    scale.eventually_nhds] with z h a b t
  exact skew_pullback h (a.differentiableAt (by simp)) (b.differentiableAt (by simp)) t

end QINilpotent.LocalScale

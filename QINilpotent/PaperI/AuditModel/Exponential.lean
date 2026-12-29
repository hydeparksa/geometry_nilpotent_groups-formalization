module

public import QINilpotent.PaperI.AuditModel.Filtration
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! From a global exponential diffeomorphism to a smooth exponential chart. The one-parameter law already fixes its value at zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace Pointwise
open scoped ContDiff Manifold
open Bundle Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {G H : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [Group H] [TopologicalSpace H] [ChartedSpace Y H]

/-- A smooth global identification carrying lines to one-parameter subgroups. -/
structure Exponential (I : ModelWithCorners ℝ E X) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace X G] (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] where
  exp : Diffeomorph 𝓘(ℝ,L) I L G ∞
  line : ∀ (v : L) (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v)

namespace Exponential

variable (A : Exponential I G L) (B : Exponential J H M)

theorem zero : A.exp 0 = 1 := by
  have t := A.line 0 0 0
  simp only [smul_zero] at t
  exact mul_left_cancel ((mul_one _).trans t).symm

variable [LieGroup I ∞ G]

theorem smooth :
    ContDiff ℝ ∞ (fun z : L × L => A.exp.symm (A.exp z.1 * A.exp z.2)) := by
  have f : ContDiff ℝ ∞ (Prod.fst : L × L → L) := contDiff_fst
  have g : ContDiff ℝ ∞ (Prod.snd : L × L → L) := contDiff_snd
  exact (A.exp.symm.contMDiff.comp
    ((A.exp.contMDiff.comp f.contMDiff).mul (A.exp.contMDiff.comp g.contMDiff))).contDiff

noncomputable def chart : ExpChart G L where
  exp := A.exp.toHomeomorph
  zero := A.zero
  line := A.line
  smooth := (A.smooth.differentiable (by simp)) _

theorem law : ContDiff ℝ ∞ A.chart.product := A.smooth

variable [LieGroup J ∞ H]

theorem smooth_of_coordinates {f : G → H}
    (h : ContDiff ℝ ∞ (fun v => B.chart.exp.symm (f (A.chart.exp v)))) :
    ContMDiff I J ∞ f := by
  refine (B.exp.contMDiff.comp (h.contMDiff.comp A.exp.symm.contMDiff)).congr (fun g => ?_)
  change f g = B.exp (B.exp.symm (f (A.exp (A.exp.symm g))))
  rw [A.exp.apply_symm_apply,B.exp.apply_symm_apply]

include A B in
theorem smooth_hom (f : G →* H) (h : Continuous f) : ContMDiff I J ∞ f :=
  A.smooth_of_coordinates B (f := f) (A.chart.logHom B.chart f h).contDiff

end Exponential

end QINilpotent.PaperI.Scaling

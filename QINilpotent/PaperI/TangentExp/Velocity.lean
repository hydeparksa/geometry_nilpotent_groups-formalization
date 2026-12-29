module

public import QINilpotent.PaperI.TangentExp.Normalise

/-! The velocity along a one-parameter subgroup is the ordinary derivative at the identity of the based map. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold

universe u v w
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)]
    [Group.IsNilpotent G] [Group.IsNilpotent H]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
local notation "𝔥" => TangentSpace 𝓘(ℝ,F) (1:H)
local notation "A" => exponentialAtOne E G
local notation "B" => exponentialAtOne F H

noncomputable def velocity (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G H : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] (f : G → H) :
    TangentSpace 𝓘(ℝ,E) (1:G) →L[ℝ] TangentSpace 𝓘(ℝ,F) (1:H) :=
  (tangentSpaceCast 𝓘(ℝ,F) (f 1) 1).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f 1)

theorem exponential_derivative (x : 𝔤) :
    ((A).chart.tangent (A).exp.contMDiff (A).exp.symm.contMDiff).symm x = x := by
  apply ((A).chart.tangent (A).exp.contMDiff (A).exp.symm.contMDiff).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (logarithm_at_one x).symm

variable {f : G → H} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (z : f 1 = 1)
include h z

theorem coordinate_derivative :
    HasFDerivAt ((B).exp.symm ∘ f ∘ (A).exp) (velocity E F f) 0 := by
  have hf := (A).exp.contMDiff
  have hg := (B).exp.symm.contMDiff
  have p := (hg.comp (h.comp hf)).contDiff.differentiable (by simp) 0
  have k := mfderiv_comp 0 (hg.mdifferentiable (by simp) _)
    ((h.comp hf).mdifferentiable (by simp) _)
  rw [mfderiv_eq_fderiv,mfderiv_comp 0 (h.mdifferentiable (by simp) _)
      (hf.mdifferentiable (by simp) _)] at k
  refine p.hasFDerivAt.congr_fderiv ?_
  ext x
  have b := DFunLike.congr_fun k x
  simp only [Function.comp_apply] at b
  rw [(A).zero,z] at b
  exact b.trans ((logarithm_at_one _).trans (congrArg (velocity E F f) (exponential_derivative x)))

theorem velocity_line (x : 𝔤) :
    HasDerivAt (fun t : ℝ => (B).exp.symm (f ((A).exp (t • x)))) (velocity E F f x) 0 := by
  have p := (hasDerivAt_id' (0:ℝ)).smul_const x
  rw [one_smul] at p
  have q : HasFDerivAt ((B).exp.symm ∘ f ∘ (A).exp) (velocity E F f) ((0:ℝ) • x) := by
    rw [zero_smul]
    exact coordinate_derivative h z
  exact q.comp_hasDerivAt (0:ℝ) p

end QINilpotent.PaperI.Main

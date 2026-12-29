module

public import QINilpotent.PaperI.SimplyConnected.Lie

/-! The exponential diffeomorphism with the tangent Lie algebra as its domain. The derivative of the logarithm is the identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
attribute [local instance] SmoothExp.Origin.smooth_three

variable (A : Exponential 𝓘(ℝ,E) G E)

noncomputable def atOne : 𝔤 ≃L[ℝ] E :=
  (A.chart.tangent A.exp.contMDiff A.exp.symm.contMDiff).toContinuousLinearEquiv

noncomputable def normalise : Exponential 𝓘(ℝ,E) G 𝔤 where
  exp := (atOne A).toDiffeomorph.trans A.exp
  line := by
    intro x s t
    change A.exp (atOne A ((s+t) • x)) = A.exp (atOne A (s • x)) * A.exp (atOne A (t • x))
    simp only [map_smul (atOne A),A.line]

theorem normalise_tangent (x : 𝔤) :
    (normalise A).chart.tangent (normalise A).exp.contMDiff
      (normalise A).exp.symm.contMDiff x = x := by
  have h : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,𝔤) (atOne A).symm :=
    (atOne A).symm.toDiffeomorph.contMDiff.mdifferentiable (by simp)
  have k := mfderiv_comp (1:G) (h _) (A.exp.symm.contMDiff.mdifferentiable (by simp) _)
  rw [mfderiv_eq_fderiv,ContinuousLinearEquiv.fderiv] at k
  exact (DFunLike.congr_fun k x).trans ((atOne A).symm_apply_apply x)

variable [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

noncomputable def exponentialAtOne (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    Exponential 𝓘(ℝ,E) G (TangentSpace 𝓘(ℝ,E) (1:G)) :=
  normalise (exponential E G).some

theorem logarithm_at_one (x : 𝔤) :
    let A := exponentialAtOne E G
    A.chart.tangent A.exp.contMDiff A.exp.symm.contMDiff x = x :=
  normalise_tangent (exponential E G).some x

end QINilpotent.PaperI.Main

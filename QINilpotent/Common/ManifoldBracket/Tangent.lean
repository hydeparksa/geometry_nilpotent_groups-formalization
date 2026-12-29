module

public import QINilpotent.Common.ManifoldBracket.Origin

/-! The tangent identification is the differential of the logarithm at the identity. Both inverse equations are the chain rule for the chart homeomorphism. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Module Filter Topology VectorField
open scoped ContDiff Manifold

variable {E M G L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)
    (a : ContMDiff 𝓘(ℝ,L) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,L) ∞ e.exp.symm)

include a b

theorem derivative_left (x : L) :
    (mfderiv I 𝓘(ℝ,L) e.exp.symm (e.exp x)).comp (mfderiv 𝓘(ℝ,L) I e.exp x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,L) x) := by
  have t := mfderiv_comp x (b.mdifferentiable (by simp) (e.exp x)) (a.mdifferentiable (by simp) x)
  rw [Homeomorph.symm_comp_self,mfderiv_id] at t
  exact t.symm

theorem derivative_right (g : G) :
    (mfderiv 𝓘(ℝ,L) I e.exp (e.exp.symm g)).comp (mfderiv I 𝓘(ℝ,L) e.exp.symm g) =
      ContinuousLinearMap.id ℝ (TangentSpace I g) := by
  have t := mfderiv_comp g (a.mdifferentiable (by simp) (e.exp.symm g)) (b.mdifferentiable (by simp) g)
  rw [Homeomorph.self_comp_symm,mfderiv_id] at t
  exact t.symm

theorem derivative_inverse (x : L) :
    (mfderiv 𝓘(ℝ,L) I e.exp x).inverse = mfderiv I 𝓘(ℝ,L) e.exp.symm (e.exp x) := by
  have q := e.derivative_right a b (e.exp x)
  rw [e.exp.symm_apply_apply] at q
  exact ContinuousLinearMap.inverse_eq q (e.derivative_left a b x)

noncomputable def tangent : GroupLieAlgebra I G ≃ₗ[ℝ] L where
  toFun := mfderiv I 𝓘(ℝ,L) e.exp.symm 1
  invFun := mfderiv 𝓘(ℝ,L) I e.exp 0
  left_inv v := by
    have q := e.derivative_right a b 1
    rw [show e.exp.symm 1 = 0 from e.exp.symm_apply_eq.mpr e.zero.symm] at q
    exact DFunLike.congr_fun q v
  right_inv v := by
    have q := e.derivative_left a b 0
    rw [e.zero] at q
    exact DFunLike.congr_fun q v
  map_add' v w := map_add _ _ _
  map_smul' t v := map_smul _ _ _

variable [LieGroup I ∞ G]

theorem smooth_product : ContDiff ℝ ∞ e.product := by
  have f : ContMDiff 𝓘(ℝ,L × L) 𝓘(ℝ,L) ∞ Prod.fst := contMDiff_iff_contDiff.mpr contDiff_fst
  have g : ContMDiff 𝓘(ℝ,L × L) 𝓘(ℝ,L) ∞ Prod.snd := contMDiff_iff_contDiff.mpr contDiff_snd
  exact contMDiff_iff_contDiff.mp (b.comp ((a.comp f).mul (a.comp g)))

end QINilpotent.ExpChart

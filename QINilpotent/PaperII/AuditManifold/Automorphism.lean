module

public import QINilpotent.PaperII.AuditManifold.Distance

/-! In exponential coordinates the derivative at the identity of a linear transformation of the group is its conjugate by the tangent identification. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] (e : ExpChart G E)
    (a : ContMDiff 𝓘(ℝ,E) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,E) ∞ e.exp.symm)
    [FiniteDimensional ℝ E]

omit [LieGroup I ∞ G] in
theorem linear_smooth (A : E ≃ₗ[ℝ] E) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A :=
  contMDiff_iff_contDiff.mpr A.toLinearMap.toContinuousLinearMap.contDiff

include a b
omit [LieGroup I ∞ G] in
theorem conjugate_smooth (A : E ≃ₗ[ℝ] E) : ContMDiff I I ∞ (e.exp ∘ A ∘ e.exp.symm) :=
  a.comp ((linear_smooth A).comp b)

omit [LieGroup I ∞ G] in
theorem conjugate_derivative (A : E ≃ₗ[ℝ] E) (v : GroupLieAlgebra I G) :
    (e.tangent a b).symm (A (e.tangent a b v)) = tangentSpaceCast I _ 1
      (mfderiv I I (e.exp ∘ A ∘ e.exp.symm) 1 v) := by
  have d := (linear_smooth A).mdifferentiable (by simp)
  have f := b.mdifferentiable (by simp)
  have q := mfderiv_comp 1 (a.mdifferentiable (by simp) ((A ∘ e.exp.symm) 1)) ((d.comp f) 1)
  rw [mfderiv_comp 1 (d (e.exp.symm 1)) (f 1),mfderiv_eq_fderiv] at q
  have r (x : E) : fderiv ℝ A x = A.toLinearMap.toContinuousLinearMap :=
    A.toLinearMap.toContinuousLinearMap.hasFDerivAt.fderiv
  have z : e.exp.symm 1 = 0 := e.exp.symm_apply_eq.mpr e.zero.symm
  have z' : (A ∘ e.exp.symm) 1 = 0 := by rw [Function.comp_apply,z,map_zero]
  rw [r,z',z] at q
  exact DFunLike.congr_fun q.symm v

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
theorem conjugate_space (A : E ≃ₗ[ℝ] E) (U : Submodule ℝ (GroupLieAlgebra I G))
    (p : (U.map (e.tangent a b).toLinearMap).map A.toLinearMap = U.map (e.tangent a b).toLinearMap) :
    U.map (((e.tangent a b).trans A).trans (e.tangent a b).symm).toLinearMap = U := by
  let T := e.tangent a b
  change U.map (T.symm.toLinearMap.comp (A.toLinearMap.comp T.toLinearMap)) = U
  change (U.map T.toLinearMap).map A.toLinearMap = _ at p
  rw [Submodule.map_comp,Submodule.map_comp,p,← Submodule.map_comp,LinearEquiv.symm_comp,
    Submodule.map_id]

end QINilpotent.PaperII.Audit

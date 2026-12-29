module

public import QINilpotent.PaperII.AuditManifold.Automorphism

/-! Translate the exponential-coordinate criterion to a statement about all bilipschitz embeddings of the Lie group in its horizontal distance. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Stratification
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] [FiniteDimensional ℝ E] (h : Stratification I j W c)
    (e : ExpChart G E)
    (a : ContMDiff 𝓘(ℝ,E) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,E) ∞ e.exp.symm)
    [FiniteDimensional ℝ V] [IsTopologicalGroup G]

include h

theorem criterion (aff : let _ := (h.layers e a b).metric;
    globalAffinity (h.layers e a b).dilations) : Rigid I j W := by
  let L := h.layers e a b
  let _ := L.metric
  have := L.isometric
  intro F hf
  obtain ⟨A,br,gr,f⟩ := L.criterion.mpr aff F ((bilipschitz_iff e a b j F).mp hf)
  have product (x y : E) : A (e.product (x,y)) = e.product (A x,A y) :=
    Variation.integrate L.stratified (A := A.toLinearMap.toContinuousLinearMap) br x y
  let U : G ≃* G := {
    toFun := e.exp ∘ A ∘ e.exp.symm
    invFun := e.exp ∘ A.symm ∘ e.exp.symm
    left_inv := fun g => by simp
    right_inv := fun g => by simp
    map_mul' := by
      intro g k
      obtain ⟨x,rfl⟩ := e.exp.surjective g
      obtain ⟨y,rfl⟩ := e.exp.surjective k
      simp only [Function.comp_apply,e.exp.symm_apply_apply]
      change e.exp (A (e.product (x,y))) = _
      rw [product,ExpChart.product,e.exp.apply_symm_apply] }
  refine ⟨U,conjugate_smooth e a b A,conjugate_smooth e a b A.symm,?_,
    ((e.tangent a b).trans A).trans (e.tangent a b).symm,conjugate_derivative e a b A,?_,
    fun k => conjugate_space e a b A (W k) (gr k)⟩
  · intro g
    change F g = F 1 * e.exp (A (e.exp.symm g))
    simpa only [e.exp.apply_symm_apply] using f (e.exp.symm g)
  intro x y
  simp only [LinearEquiv.trans_apply,e.tangent_bracket a b,br,e.inverse_bracket a b]

end QINilpotent.PaperII.Audit.Stratification

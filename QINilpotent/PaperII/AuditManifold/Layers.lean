module

public import QINilpotent.PaperII.AuditManifold.Nilpotent
public import QINilpotent.PaperII.AuditDistance.Criterion

/-! The differential of the logarithm transports a manifold stratification to the exponential model, including its nondegeneracy condition. -/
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

variable [IsTopologicalGroup G]

include h

theorem layers :
    Layers e ((e.tangent a b).toLinearMap.comp j)
      (fun k => (W k).map (e.tangent a b).toLinearMap) c := by
  refine ⟨e.smooth_product a b,(e.tangent a b).injective.comp h.injective,?_,?_,?_,
    LinearMap.iSupIndep_map _ (e.tangent a b).injective h.direct,?_⟩
  · rw [LinearMap.range_comp,h.start]
  · intro k
    rw [h.step,Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨v,y,m,rfl⟩,rfl⟩
      exact ⟨v,e.tangent a b y,⟨y,m,rfl⟩,(e.tangent_bracket a b (j v) y).symm⟩
    · rintro ⟨v,_,⟨y,m,rfl⟩,rfl⟩
      exact ⟨_,⟨v,y,m,rfl⟩,e.tangent_bracket a b (j v) y⟩
  · rw [← Submodule.map_iSup,h.total,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (e.tangent a b).surjective
  · rw [h.stop,Submodule.map_bot]

variable [FiniteDimensional ℝ V]

theorem first_iff : let _ := (h.layers e a b).metric;
    (h.layers e a b).stratified.tensor.first = ⊥ ↔
    ∀ x : V, (∀ z ∈ W 1, ⁅j x,z⁆ = 0) → x = 0 := by
  let _ := (h.layers e a b).metric
  refine Iff.trans (h.layers e a b).first_iff ?_
  constructor
  · intro g x z
    apply g x
    rintro _ ⟨u,m,rfl⟩
    change e.ad (e.tangent a b (j x)) (e.tangent a b u) = _
    rw [← e.tangent_bracket a b,z _ m,map_zero]
  · intro g x z
    apply g x
    intro u m
    apply (e.tangent a b).injective
    rw [e.tangent_bracket a b,map_zero]
    exact z _ ⟨u,m,rfl⟩

end QINilpotent.PaperII.Audit.Stratification

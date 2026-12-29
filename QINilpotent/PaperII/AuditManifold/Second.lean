module

public import QINilpotent.PaperII.AuditManifold.Criterion
public import QINilpotent.PaperII.SecondProof.Global

/-! The second proof of aff:main for the ordinary Lie algebra and the intrinsic horizontal distance, given a smooth exponential chart. -/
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

include h a b in
theorem second (hs : ∀ x : V, (∀ z ∈ W 1, ⁅j x,z⁆ = 0) → x = 0) :
    Rigid I j W := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective _ (h.layers e a b).injective
  let _ := (h.layers e a b).metric
  have := (h.layers e a b).isometric
  exact h.criterion e a b
    (SecondProof.affinity (h.layers e a b).stratified ((h.first_iff e a b).mpr hs))

end QINilpotent.PaperII.Audit.Stratification

module

public import QINilpotent.PaperI.ConeEmbedding.Hits

/-! Every bilipschitz embedding of a stratified group into itself is onto. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology MeasureTheory Measure Metric PaperII.Degree PaperII.Weak
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {x : G} {A F : G → G} {K J : ℝ≥0}
    (hf : LipschitzWith K F) (hi : AntilipschitzWith J F)
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

include H hf hi

theorem embedding_onto : Function.Surjective F := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.isEmbedding.secondCountableTopology
  exact onto hf hi H haar

theorem embedding_equiv :
    ∃ B : G ≃ G, (∀ x, B x = F x) ∧ LipschitzWith K B ∧ LipschitzWith J B.symm := by
  let B := Equiv.ofBijective F ⟨hi.injective,embedding_onto hf hi H⟩
  refine ⟨B,fun _ => rfl,hf,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have he : dist (B.symm x) (B.symm y) ≤ J * dist (B (B.symm x)) (B (B.symm y)) :=
    hi.le_mul_dist _ _
  rwa [B.apply_symm_apply,B.apply_symm_apply] at he

end QINilpotent.PaperI.Geometry

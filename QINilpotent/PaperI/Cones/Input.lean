module

public import QINilpotent.PaperII.FirstProof.Global
public import QINilpotent.PaperII.Statements.Translation

/-! Paper I §8, Input in:affinity. Part (1) is the first theorem of
Paper II. For part (2), invariance under the full graded
group supplies the differential invariance needed in Paper II. The
specified block can be taken at any point of differentiation. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open PaperII MeasureTheory Measure NNReal TopologicalSpace Module

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {E : Submodule ℝ V}
    {B : G ≃ G} {K J : ℝ≥0} {a : V →ₗ[ℝ] V} {o : G}

theorem affinity (hs : H.tensor.first = ⊥) : globalAffinity D :=
  FirstProof.affinity H hs

theorem translation_comparison (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (ha : blockAt H.horizontal B o a) (hc : H.tensor.common = ⊥)
    (inv : invariantUnder (fullGroup H.horizontal) E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, H.tensor.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ H.tensor.restricted E, H.tensor.T x y z = 0) ∧
        affineLeaf H.horizontal E (H.tensor.restricted E))) :
    ∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ H.tensor.comparison E := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have stable (x : G) (b : V →ₗ[ℝ] V) (hb : blockAt H.horizontal B x b) : E.map b = E := by
    let g := LinearEquiv.ofBijective b (H.block_equiv hf hi hb).1
    exact inv g (blockAt.mem_fullGroup (a := g) hb hf hi)
  exact Statements.intro_translation H (μ := haar) hf hi one hc
    (Filter.Eventually.of_forall stable) branch ha

end QINilpotent.PaperI.Cones

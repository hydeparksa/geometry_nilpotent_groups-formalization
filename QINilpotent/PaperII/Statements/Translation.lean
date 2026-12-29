module

public import QINilpotent.PaperII.Carnot.Comparison

/-! Paper II, intro:translation. The projection conclusion at any chosen Pansu block follows from the stronger translation formula of §2. -/
@[expose] public section
namespace QINilpotent.PaperII.Statements
open Module NNReal MeasureTheory Measure Filter Topology TopologicalSpace

universe u v w
variable {G : Type u} {L : Type v} {V : Type w} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    {B : G ≃ G} {K J : ℝ≥0} {E : Submodule ℝ V} {a : V →ₗ[ℝ] V} {o : G}

theorem intro_translation (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (hc : H.tensor.common = ⊥)
    (inv : ∀ᵐ x ∂μ, ∀ b, blockAt H.horizontal B x b → E.map b = E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, H.tensor.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ H.tensor.restricted E, H.tensor.T x y z = 0) ∧
        affineLeaf H.horizontal E (H.tensor.restricted E)))
    (ha : blockAt H.horizontal B o a) :
    ∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ H.tensor.comparison E := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  obtain ⟨A,lim,gr,lift⟩ := ha
  exact (H.comparison hf hi one hc inv branch lim gr lift).1

end QINilpotent.PaperII.Statements

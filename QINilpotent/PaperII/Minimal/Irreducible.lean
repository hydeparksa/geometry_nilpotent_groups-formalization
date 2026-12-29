module

public import QINilpotent.PaperII.Differentiation.Pansu
public import QINilpotent.PaperII.Carnot.Block
public import QINilpotent.PaperII.Weak.Criterion

/-! Paper II §2, red:minimal. The rank hypothesis supplies all the
quotient cases. Differentiation on each leaf and invariance of the
triple then give the irreducibility statement for a normalised map. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module MeasureTheory Measure NNReal TopologicalSpace

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem lower_quotients (lower : smallerRank.{u,v,w} c (finrank ℝ V)) :
    lowerQuotients H.horizontal H.tensor := by
  intro E _ _ N rank tensor
  refine ⟨leafSpace e i E,H.leafChart E,(H.leaf_invariant E).restrict,(H.leaf E).horizontal,
    ⟨(H.leaf E).triangular⟩,H.leaf_projection E,H.blocks_on_leaf E ?_,
    H.smaller_quotient E lower rank tensor⟩
  intro f k j hf _
  exact (H.leaf E).ae_block haar hf

variable {μ : Measure G} [IsHaarMeasure μ] {B : G ≃ G} {K J : ℝ≥0} {E : Submodule ℝ V}

theorem irreducible (lower : smallerRank.{u,v,w} c (finrank ℝ V)) (hs : H.tensor.first = ⊥)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (id : blockAt H.horizontal B 1 LinearMap.id) (nontrivial : ∃ x, B x ≠ x)
    (inv : ∀ᵐ x ∂μ, ∀ a, blockAt H.horizontal B x a → E.map a = E) :
    E = ⊥ ∨ E = ⊤ := by
  apply H.truncation.irreducible (μ := μ) H.grading H.smooth hf hi one hs H.generates
    (H.lower_quotients lower) _ id nontrivial
  filter_upwards [H.ae_block μ hf, inv] with x hx h
  obtain ⟨a,ha⟩ := hx
  obtain ⟨bij,act⟩ := H.block_equiv hf hi ha
  exact ⟨LinearEquiv.ofBijective a bij,ha,h a ha,act⟩

end QINilpotent.PaperII.Stratified

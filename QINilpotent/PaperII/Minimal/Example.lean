module

public import QINilpotent.PaperII.Minimal.Normalise

/-! Paper II §2, red:minimal. A failure at least horizontal rank
produces a normalised map with irreducible horizontal action. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal Module TopologicalSpace

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

def irreducibleBlocks (P : Horizontal e D V) (μ : Measure G) (B : G ≃ G) : Prop :=
  ∀ E : Submodule ℝ V, (∀ᵐ x ∂μ, ∀ a, blockAt P B x a → E.map a = E) → E = ⊥ ∨ E = ⊤

theorem Stratified.exists_normalised (failure : ¬affineProjection H.horizontal) :
    ∃ B, Normalised H.horizontal μ B := by
  unfold affineProjection at failure
  push Not at failure
  obtain ⟨B,k,j,hf,hi,bad⟩ := failure
  obtain ⟨x,⟨a,ha⟩,good⟩ := ((H.ae_block μ hf).and (ae_essential H.horizontal μ B)).exists
  obtain ⟨bij,_⟩ := H.block_equiv hf hi ha
  have ess := good a ha
  obtain ⟨A,lim,gr,lift⟩ := ha
  let T := MulEquiv.ofBijective A (lim.bijective hf hi)
  refine ⟨normalise B x T,normalised_at (a := LinearEquiv.ofBijective a bij) H.generates
    hf hi ?_ lim gr lift ess⟩
  rintro ⟨d,h⟩
  obtain ⟨y,hy⟩ := bad d
  exact hy (h y)

theorem Stratified.minimal (lower : smallerRank.{u,v,w} c (finrank ℝ V)) (hs : H.tensor.first = ⊥)
    (failure : ¬affineProjection H.horizontal) :
    ∃ B, Normalised H.horizontal μ B ∧ irreducibleBlocks H.horizontal μ B := by
  obtain ⟨B,h⟩ := H.exists_normalised μ failure
  obtain ⟨_,hf,hi⟩ := h.bilip
  exact ⟨B,h,fun _ inv => H.irreducible lower hs hf hi h.one h.attained h.moved inv⟩

end QINilpotent.PaperII

module

public import QINilpotent.PaperI.BoxModel.Pullback

/-! Uniform models for the pullbacks of all based bilipschitz maps with the given forward bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open MeasureTheory.Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable [IsIsometricSMul G G] {ι : Type*} [Fintype ι] (f : Flag.Frame H.tensor ι)
    {A : V ≃ₗ[ℝ] V} {K J : ℝ≥0} {B : G ≃ G} {o : G}
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (S : Stratified d D' j m)
    {π : N →* G} (h : Flow.Graded e i d j π LinearMap.id)
attribute [local instance] Horizontal.normal_I

include h in
theorem uniform_models (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : N → V} (B : G ≃ G) {J : ℝ≥0},
      B 1 = 1 → LipschitzWith K B → LipschitzWith J B.symm →
      (∀ w, H.horizontal.p (B (π w)) = F w) → ∃ A, Model f S.horizontal C F A := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  obtain ⟨C,hC,k⟩ := uniform_block H K
  refine ⟨C,hC,?_⟩
  intro F B J ho hf hi he
  obtain ⟨o,a,ha⟩ := (H.ae_block haar hf).exists
  let A := LinearEquiv.ofBijective a (H.block_equiv hf hi ha).1
  have hb : blockAt H.horizontal B o A.toLinearMap := ha
  exact ⟨A,pullback_model H f S h hf hi ho hb (k B hf o A hb) he⟩

end QINilpotent.PaperI.Geometry

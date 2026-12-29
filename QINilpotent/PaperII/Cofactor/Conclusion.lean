module

public import QINilpotent.PaperII.Cofactor.Piola
public import QINilpotent.PaperII.Cofactor.NullPreimage

/-! Paper II, red:cofactor. Both the horizontal block and the full
signed determinant are evaluated at the same Pansu differential.
The pointwise conclusions hold for every direction and test function
on a single set of full measure. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Forms
open Weak

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] {F : G → G} {x : G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]

theorem red_cofactor (hf : LocallyLipschitz F) :
    (∀ Y, LocalField μ (H.cofactorField F Y) ∧ divFree μ e i (H.cofactorField F Y)) ∧
    (∀ x Y, i (H.cofactorField F Y x) = adjugate (pansu e D F x) (i Y)) ∧
    (∀ x (h : signed e D F x ≠ 0) (Y : V), H.cofactorField F Y x =
      signed e D F x • (LinearEquiv.ofBijective _ (H.block_bijective hf h)).symm Y) ∧
    (∀ᵐ x ∂μ, ∀ Y : V, HasDerivAt (along e (i Y) (H.horizontal.p ∘ F) x)
        (H.pansuBlock F x Y) 0 ∧
      ∀ η : G → ℝ, Weak.smooth e η →
      HasDerivAt (along e (i (H.cofactorField F Y x)) (η ∘ F) x)
        (signed e D F x * gradient e η (F x) (i Y)) 0) ∧
    (∀ s : Set G, μ s = 0 → μ ({x | pansuAt D F x ∧ signed e D F x ≠ 0} ∩ F ⁻¹' s) = 0) :=
  ⟨fun Y => ⟨H.cofactor_field μ hf Y,H.cofactor_divergence μ hf Y⟩,
    H.cofactor_incl hf,fun _ h => H.cofactor_regular hf h,
    (H.ae_pansu μ hf).mono fun _ h Y =>
      ⟨H.block_deriv h Y,fun _ hη => H.cofactor_chain hf h hη Y⟩,
    fun _ => regular_preimage D μ e hf⟩

end QINilpotent.PaperII.Stratified

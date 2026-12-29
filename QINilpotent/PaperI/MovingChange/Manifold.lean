module

public import QINilpotent.PaperI.TangentMoving.Theorem
public import QINilpotent.PaperI.MovingChange.Theorem

/-! Paper I, the conditional full lift in intro:moving and th:moving.
The limiting law and the smoothing are prescribed. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal
open Geometry Moving

universe u v w
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)]
    [Group.IsNilpotent G] [Group.IsNilpotent H]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
local notation "𝔥" => TangentSpace 𝓘(ℝ,F) (1:H)
local notation "A" => exponentialAtOne E G
local notation "B" => exponentialAtOne F H
attribute [local instance] SmoothExp.Origin.smooth_three
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

variable {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {T : Hull.Motion G Ω} {μ : ProbabilityMeasure Ω}
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] {σ : Measure Z} [IsProbabilityMeasure σ]
    [MeasurableSpace (TangentSpace 𝓘(ℝ,E) (1:G))]
    [BorelSpace (TangentSpace 𝓘(ℝ,E) (1:G))]
    {η : Measure (TangentSpace 𝓘(ℝ,E) (1:G))} [Measure.IsAddHaarMeasure η]

/-- Agreement of almost every component on the common kernel gives a
lift on every graded layer. One limiting law along one subsequence suffices. -/
theorem moving_agreement {K c : ℝ} {f : ℕ → G → H} (h : ∀ n, QuasiIsometry K c (f n))
    (p : ℕ → G) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (FR : Estimates.Heat.Input.{0,w}) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
    let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
    ∀ {P : Split (groupFiltration (A).law)} {Q : Split (groupFiltration (B).law)}
      (Φ : Identification P Q),
      (∀ x : 𝔤, Tendsto (fun n => Q.dil (r n)⁻¹ ((B).exp.symm
        ((f n (p n))⁻¹ * f n (p n * (A).exp (P.dil (r n) x))))) atTop (𝓝 (Φ.map x))) →
      ∀ {φ : 𝔤 → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ≤ φ → (∫ y, φ y ∂η) = 1 →
      ∀ (S : Samples T (A).chart (B).chart) {U : ℕ → G → H} {J : ℝ} {ξ : ℕ → Ω},
        (∀ n g, dist (rebased (f n) (p n) g) (U n g) ≤ J) →
        (∀ n, S.map (ξ n) = rebased (U n) 1) →
      ∀ {s : ℕ → ℕ}, Tendsto s atTop atTop →
        ScaledLimit T η φ P (r ∘ s) (ξ ∘ s) μ →
      ∀ a : T.Resolution μ σ, S.Agrees P Q a →
        ∃ b : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, ∀ i, ∀ x ∈ (layer 𝔤 i).toSubmodule,
          b x - Φ.map (P.pr i x) ∈ (layer 𝔥 (i+1)).toSubmodule := by
  intro _ _ P Q Φ lim φ sm co nn mass S U J ξ close based s hs law a agree
  exact prescribed_lift (moving_smoothing Φ (riemannian_subdivision 𝓘(ℝ,E))
    (riemannian_subdivision 𝓘(ℝ,F)) a FR hr (fun n => quasi_rebased (h n) (p n)) lim
    sm co nn mass S close based hs law agree)

end QINilpotent.PaperI.Main

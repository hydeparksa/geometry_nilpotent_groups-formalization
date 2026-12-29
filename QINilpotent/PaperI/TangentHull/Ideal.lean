module

public import QINilpotent.PaperI.TangentHull.Data

/-! Paper I, intro:ideal. The least attained ideal is an ideal of the tangent Lie algebra of the target. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal

universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable (T : SmoothHull μ E F G H)
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

/-- Use a subset as the argument of attainment so that the comparison of
the two descriptions of the bracket does not affect the probability space. -/
def SmoothHull.Attained (N : Set 𝔥) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  ∃ (b : Ω → 𝔥) (v : 𝔤 → Ω → 𝔥), WeakLog T.shift.koopman (A).chart b v ∧
    ∀ x, ∀ᵐ o ∂μ, T.regular.changedJet b v x o - (∫ u, T.regular.changedJet b v x u ∂μ) ∈ N

private def IdealConclusion (L : Type*) [LieRing L] [LieAlgebra ℝ L] (p : Set L → Prop) : Prop :=
  ∃ I : LieIdeal ℝ L, p I ∧ (∀ J : LieIdeal ℝ L, p J → I ≤ J) ∧
    Central I ∧ Detection.fourth I = ⊥

private theorem compare {L : Type*} (p : Set L → Prop) (r s : LieRing L)
    (a : @LieAlgebra ℝ L _ r) (b : @LieAlgebra ℝ L _ s)
    (eq : r = s) (h : a.toModule.toSMul = b.toModule.toSMul) :
    @IdealConclusion L r a p → @IdealConclusion L s b p := by
  subst s
  have t : a = b := LieAlgebra.ext (congrArg (@SMul.smul ℝ L) h)
  subst b
  exact id

theorem least_discrepancy (FR : Estimates.Heat.Input.{0,w}) :
    ∃ I : LieIdeal ℝ 𝔥, T.Attained I ∧
      (∀ J : LieIdeal ℝ 𝔥, T.Attained J → I ≤ J) ∧
      Central I ∧ Detection.fourth I = ⊥ := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  refine compare T.Attained (ExpChart.lieRing (B).law) inferInstance
    (ExpChart.lieAlgebra (B).law) inferInstance ring_at_one rfl ?_
  exact T.regular.least_discrepancy (groupFiltration (B).law) (groupFiltration (A).law)
    (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) FR

end QINilpotent.PaperI.Main

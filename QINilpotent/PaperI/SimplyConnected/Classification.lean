module

public import QINilpotent.PaperI.AuditModel.Theorem
public import QINilpotent.Common.ManifoldLift.Theorem

/-! Paper I, main:classification, for simply connected nilpotent Lie groups. The exponential diffeomorphisms are constructed within Lean. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold

universe u v w
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) G]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

theorem exponential (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    Nonempty (Exponential 𝓘(ℝ,E) G E) := by
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_nilpotent E G
  exact ⟨⟨⟨e.exp.toEquiv,a,b⟩,e.line⟩⟩

theorem classification [Group.IsNilpotent G] [Group.IsNilpotent H]
    (FR : Estimates.Heat.Input.{0,w}) :
    (∃ (f : G → H) (K c : ℝ), QuasiIsometry K c f) ↔
      ∃ f : G ≃* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm := by
  obtain ⟨A⟩ := exponential E G
  obtain ⟨B⟩ := exponential F H
  exact riemannian_classification A B FR

end QINilpotent.PaperI.Main

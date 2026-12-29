module

public import QINilpotent.PaperI.SimplyConnected.Classification
public import QINilpotent.Common.ManifoldBracket.Comparison
public import QINilpotent.PaperI.AuditModel.Algebra

/-! The same classification when nilpotence is stated for the two tangent Lie algebras. -/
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

attribute [local instance] SmoothExp.Origin.smooth_three

theorem nilpotence (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] [SimplyConnectedSpace G] :
    Group.IsNilpotent G ↔ LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  have compare (e : ExpChart G E) (a : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp)
      (b : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm) :
      Group.IsNilpotent G ↔ LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G) := by
    let l := e.smooth_product a b
    let _ := ExpChart.lieRing l
    let _ := ExpChart.lieAlgebra l
    let X : GroupLieAlgebra 𝓘(ℝ,E) G ≃ₗ⁅ℝ⁆ E := { e.tangent a b with
      map_lie' := fun {v w} => e.tangent_bracket a b v w }
    exact (nilpotence_iff l).trans X.nilpotent_iff_equiv_nilpotent.symm
  constructor
  · intro h
    obtain ⟨e,a,b⟩ := SmoothExp.chart_of_nilpotent E G
    exact (compare e a b).mp h
  intro h
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_lie E G h
  exact (compare e a b).mpr h

theorem lie_classification
    (n : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G))
    (m : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,F) H))
    (FR : Estimates.Heat.Input.{0,w}) :
    (∃ (f : G → H) (K c : ℝ), QuasiIsometry K c f) ↔
      ∃ f : G ≃* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm := by
  have := (nilpotence E G).mpr n
  have := (nilpotence F H).mpr m
  exact classification FR

end QINilpotent.PaperI.Main

module

public import QINilpotent.PaperI.AuditHypotheses.Comparison
public import QINilpotent.PaperI.SimplyConnected.Lie

/-! Paper I, main:classification. The groups are given with their
original smooth structures. The proof constructs both Riemannian
distances and uses an independent radius for coarse density. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set Scaling Bundle Manifold
open scoped ContDiff Manifold

universe w
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [SimplyConnectedSpace G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup 𝓘(ℝ,F) ∞ H] [SimplyConnectedSpace H]

theorem classification_on_groups [Group.IsNilpotent G] [Group.IsNilpotent H]
    (FR : Estimates.Heat.Input.{0,w}) :
    (∃ f : G → H, QuasiIsometryFor (chosenDistance E G) (chosenDistance F H) f) ↔
      ∃ f : G ≃* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm := by
  let _ := chosenMetric E G
  let _ := chosenMetric F H
  let _ := chosenBundle E G
  let _ := chosenBundle F H
  obtain ⟨_,_,_⟩ := chosen_geometry E G
  obtain ⟨_,_,_⟩ := chosen_geometry F H
  exact (exists_congr (fun f : G → H => quasi_iff f)).trans (classification FR)

attribute [local instance] SmoothExp.Origin.smooth_three

theorem lie_classification_on_groups
    (n : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G))
    (m : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,F) H))
    (FR : Estimates.Heat.Input.{0,w}) :
    let _ := (nilpotence E G).mpr n
    let _ := (nilpotence F H).mpr m
    (∃ f : G → H, QuasiIsometryFor (chosenDistance E G) (chosenDistance F H) f) ↔
      ∃ f : G ≃* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm := by
  intro _ _
  exact classification_on_groups FR

end QINilpotent.PaperI.Main

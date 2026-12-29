module

public import QINilpotent.PaperI.AuditHypotheses.Distance
public import QINilpotent.PaperI.SimplyConnected.Classification
public import QINilpotent.PaperII.SimplyConnected.First
public import QINilpotent.PaperII.SimplyConnected.Second

/-!
# Quasi-isometric classification and global bilipschitz rigidity

Paper I proves the classification using the first route of Paper II.
The last two declarations exhibit both proofs of the affinity theorem.
-/

@[expose] public section
namespace NilpotentGeometry
open Bundle Manifold
open scoped ContDiff Manifold

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) G]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

/-- Two simply connected nilpotent Lie groups with left-invariant Riemannian
distances are quasi-isometric if and only if they are smoothly isomorphic. -/
theorem classification [Group.IsNilpotent G] [Group.IsNilpotent H] :
    (∃ (f : G → H) (K c R : ℝ), 1 ≤ K ∧ 0 ≤ c ∧ 0 ≤ R ∧
        (∀ x y, K⁻¹ * dist x y - c ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y + c) ∧
        ∀ z, ∃ x, dist z (f x) ≤ R) ↔
      ∃ f : G ≃* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm := by
  refine Iff.trans ?_ QINilpotent.PaperI.Main.classification
  apply exists_congr
  intro f
  refine Iff.trans ?_ (QINilpotent.PaperI.Main.quasi_iff f)
  constructor
  · rintro ⟨K,c,R,hK,hc,hR,h,h'⟩
    exact ⟨⟨R,hR,h'⟩,K,c,hK,hc,h⟩
  · rintro ⟨⟨R,hR,h'⟩,K,c,hK,hc,h⟩
    exact ⟨K,c,R,hK,hc,hR,h,h'⟩

end NilpotentGeometry

namespace NilpotentGeometry
open QINilpotent.PaperII.Audit
open scoped ContDiff Manifold

variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) G}
    {W : ℕ → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ,E) G)} {c : ℕ}

theorem affinityFirst (h : Stratification 𝓘(ℝ,E) j W c)
    (hs : ∀ x : V, (∀ z ∈ W 1, ⁅j x,z⁆ = 0) → x = 0) :
    Rigid 𝓘(ℝ,E) j W :=
  QINilpotent.PaperII.Main.first h hs

theorem affinitySecond (h : Stratification 𝓘(ℝ,E) j W c)
    (hs : ∀ x : V, (∀ z ∈ W 1, ⁅j x,z⁆ = 0) → x = 0) :
    Rigid 𝓘(ℝ,E) j W :=
  QINilpotent.PaperII.Main.second h hs

end NilpotentGeometry

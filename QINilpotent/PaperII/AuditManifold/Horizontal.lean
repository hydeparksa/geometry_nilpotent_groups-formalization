module

public import QINilpotent.PaperII.AuditManifold.Layers

/-! The horizontal distance is the infimum of lengths of absolutely continuous horizontal curves in the Lie group. We test absolute continuity against smooth maps to the model space. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}

structure HorizontalArc (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] (j : V →ₗ[ℝ] GroupLieAlgebra I G)
    (x y : G) (s : ℝ) (γ : ℝ → G) (v : ℝ → V) : Prop where
  duration : 0 ≤ s
  ac : ∀ u : G → E, ContMDiff I 𝓘(ℝ,E) ∞ u → AbsolutelyContinuousOnInterval (u ∘ γ) 0 s
  speed : IntervalIntegrable (fun t => ‖v t‖) volume 0 s
  horizontal : ∀ᵐ t : ℝ, t ∈ Ioc 0 s → MDifferentiableAt 𝓘(ℝ,ℝ) I γ t ∧
    mfderiv 𝓘(ℝ,ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1) =
      mulInvariantVectorField (j (v t)) (γ t)
  start : γ 0 = x
  finish : γ s = y

noncomputable def cc (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] (j : V →ₗ[ℝ] GroupLieAlgebra I G)
    (x y : G) : ℝ :=
  sInf {r | ∃ s γ v, HorizontalArc I j x y s γ v ∧ r = ∫ t in (0:ℝ)..s, ‖v t‖}

def Bilipschitz (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] (j : V →ₗ[ℝ] GroupLieAlgebra I G)
    (F : G → G) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ x y, cc I j (F x) (F y) ≤ K * cc I j x y) ∧
  ∃ K : ℝ, 0 < K ∧ ∀ x y, cc I j x y ≤ K * cc I j (F x) (F y)

def Affine (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G]
    (W : ℕ → Submodule ℝ (GroupLieAlgebra I G)) (F : G → G) : Prop :=
  ∃ U : G ≃* G, ContMDiff I I ∞ U ∧ ContMDiff I I ∞ U.symm ∧ (∀ g, F g = F 1 * U g) ∧
    ∃ A : GroupLieAlgebra I G ≃ₗ[ℝ] GroupLieAlgebra I G,
      (∀ v, A v = tangentSpaceCast I (U 1) 1 (mfderiv I I U 1 v)) ∧
      (∀ v w, A ⁅v,w⁆ = ⁅A v,A w⁆) ∧ ∀ k, (W k).map A.toLinearMap = W k

def Rigid (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] (j : V →ₗ[ℝ] GroupLieAlgebra I G)
    (W : ℕ → Submodule ℝ (GroupLieAlgebra I G)) : Prop :=
  ∀ F : G → G, Bilipschitz I j F → Affine I W F

end QINilpotent.PaperII.Audit

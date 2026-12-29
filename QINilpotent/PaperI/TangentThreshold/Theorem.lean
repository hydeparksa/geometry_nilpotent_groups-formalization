module

public import QINilpotent.PaperI.TangentHull.Marks
public import QINilpotent.PaperI.AuditThreshold.Positive

/-! Paper I, intro:threshold and th:threshold. The logarithms and the velocity in both markings are taken in the tangent Lie algebras. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal

universe u v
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
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

noncomputable def SmoothHull.firstError (p : 𝔥 →ₗ[ℝ] V) (g : G) (o : Ω) : V :=
  p ((B).exp.symm (T.map o g)) - T.first p ((A).exp.symm g)

/-- The positive half of the threshold theorem, with the growth bound on the
given manifold and with convergence in operator norm. The rate holds even
when the integral diverges. -/
theorem threshold (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y))
    {w : ℝ → ℝ} (hw : Threshold.Envelope w)
    (growth : ∃ K : ℝ, ∀ᶠ r in atTop, ∀ g, dist 1 g ≤ r →
      lpNorm (T.firstError p g) 2 μ ≤ K * w r) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
    ∃ Q : (ℕ → Values V (Hilbert μ)) → ℕ → 𝔤 →L[ℝ] W,
      (∀ z j x, Q z j x = T.secondSeq p q β z j x) ∧
      (∀ P, T.Common P → ∃! z, T.Primitive P p z) ∧
      (Threshold.IntegrableGrowth w → ∃ Z : 𝔤 →L[ℝ] W, ∀ P, T.Common P →
        ∀ z, T.Primitive P p z → Tendsto (Q z) atTop (𝓝 Z)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Threshold.Flag (A).chart T.shift.koopman ι),
        let P := fun j => (J.cuts T.regular.strong j).P
        T.Common P ∧ ∀ z, T.Primitive P p z →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖Q z j‖ ≤ C * Threshold.budget w j := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let D := groupFiltration (B).law
  let O := ordinary_of_maps D p q β (fun x y => by rw [logarithm_bracket,br])
    onto (ker.trans (series_at_one 1).symm)
  obtain ⟨Q,h⟩ := T.regular.threshold D (groupFiltration (A).law)
    (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) O hw growth
  exact ⟨Q,h.formula,h.exists_unique,h.converges,h.rate⟩

end QINilpotent.PaperI.Main

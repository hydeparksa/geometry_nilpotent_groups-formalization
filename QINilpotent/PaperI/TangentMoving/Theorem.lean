module

public import QINilpotent.PaperI.TangentMoving.Lift

/-! Paper I, intro:moving and th:moving. The marked quotient and the full lift are expressed in the tangent Lie algebras. -/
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

theorem quasi_rebased {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {K c : ℝ} {f : G → H} (h : QuasiIsometry K c f) (b : G) :
    QuasiIsometry K c (rebased f b) := by
  apply Hull.based_metric (f := fun x => f (b*x)) _ (f b)⁻¹
  refine ⟨h.factor,h.error,?_,?_,?_⟩
  · intro x y
    simpa only [dist_mul_left] using h.upper (b*x) (b*y)
  · intro x y
    simpa only [dist_mul_left] using h.lower (b*x) (b*y)
  · intro z
    obtain ⟨x,hx⟩ := h.dense z
    exact ⟨b⁻¹*x,by simpa only [mul_inv_cancel_left] using hx⟩

/-- The maps need not be based or measurable. It suffices that the scaled
logarithms converge at each fixed input after moving the origin. -/
theorem moving {K c : ℝ} {f : ℕ → G → H} (h : ∀ n, QuasiIsometry K c (f n))
    (p : ℕ → G) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (FR : Estimates.Heat.Input.{0,w}) :
    let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
    let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
    ∀ {P : Split (groupFiltration (A).law)} {Q : Split (groupFiltration (B).law)}
      (Φ : Identification P Q),
      (∀ x : 𝔤, Tendsto (fun n => Q.dil (r n)⁻¹ ((B).exp.symm
        ((f n (p n))⁻¹ * f n (p n * (A).exp (P.dil (r n) x))))) atTop (𝓝 (Φ.map x))) →
      (∃ b : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, ∀ x : 𝔤, ∀ y z : 𝔥,
        ⁅y,⁅z,b x - Φ.map x⁆⁆ ∈ (layer 𝔥 3).toSubmodule) ∧
      ((∀ z : 𝔤, (∀ x y : 𝔤, ⁅x,⁅y,z⁆⁆ ∈ (layer 𝔤 3).toSubmodule) →
          z ∈ (layer 𝔤 1).toSubmodule) →
        ∃ b : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, ∀ i, ∀ x ∈ (layer 𝔤 i).toSubmodule,
          b x - Φ.map (P.pr i x) ∈ (layer 𝔥 (i+1)).toSubmodule) := by
  intro _ _ P Q Φ lim
  have t := th_moving_metric Φ (riemannian_subdivision 𝓘(ℝ,E))
    (riemannian_subdivision 𝓘(ℝ,F)) hr (fun n => quasi_rebased (h n) (p n)) lim FR
  exact ⟨common_lift t, fun z => prescribed_lift (t.full (common_zero P z))⟩

end QINilpotent.PaperI.Main

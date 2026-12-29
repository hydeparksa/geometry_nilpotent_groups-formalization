module

public import QINilpotent.PaperI.AuditMarked.Fourth
public import QINilpotent.PaperI.AuditTangentChoice.Extension

/-! Paper I, consequences of th:main. The first marking determines the associated graded map and the lift to the class-four quotients retains both prescribed markings. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set Choices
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
local notation "𝔸" => exponentialAtOne E G
local notation "𝔹" => exponentialAtOne F H
attribute [local instance] SmoothExp.Origin.smooth_three
variable (T : SmoothHull μ E F G H)
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

variable {P R : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem marked_class_four (FR : Estimates.Heat.Input.{0,w}) (hP : T.Common P)
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y))
    (z : ℕ → Values V (Hilbert μ)) (hz : T.Primitive P p z)
    (U : Submodule ℝ (ℕ → ℝ)) (L : U →ₗ[ℝ] ℝ) (sub : converging ≤ U)
    (lim : ∀ a : U, ∀ t : ℝ, Tendsto (a : ℕ → ℝ) atTop (𝓝 t) → L a = t)
    (dom : ∀ x (l : Dual ℝ W), (fun j => l (T.secondSeq p q β z j x)) ∈ U) :
    ∃ (B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) (C : (𝔤 ⧸ layer 𝔤 4) ≃ₗ⁅ℝ⁆ (𝔥 ⧸ layer 𝔥 4))
      (π₁ : (𝔥 ⧸ layer 𝔥 4) →ₗ[ℝ] V) (π₂ : (𝔥 ⧸ layer 𝔥 4) →ₗ[ℝ] W),
      (∀ y, π₁ (LieIdeal.mkQ (layer 𝔥 4) y) = p y) ∧
      (∀ y, π₂ (LieIdeal.mkQ (layer 𝔥 4) y) = q y) ∧
      (∀ x, C (LieIdeal.mkQ (layer 𝔤 4) x) = LieIdeal.mkQ (layer 𝔥 4) (B x)) ∧
      (∀ x, π₁ (C (LieIdeal.mkQ (layer 𝔤 4) x)) = T.first p x) ∧
      (∀ x (l : Dual ℝ W), l (π₂ (C (LieIdeal.mkQ (layer 𝔤 4) x))) = L ⟨_,dom x l⟩) ∧
      ∀ B' : 𝔤 →ₗ⁅ℝ⁆ 𝔥, (∀ x, p (B' x) = T.first p x) →
        ∀ n : ℕ, ∀ x ∈ layer 𝔤 n, B x - B' x ∈ layer 𝔥 (n+1) := by
  obtain ⟨B,h,a⟩ := (marked_rigidity T FR hP p q onto ker β br).2 z hz U L sub lim dom
  obtain ⟨C,π₁,π₂,t,s,e,r,m⟩ := class_four B p q ker β br
  refine ⟨B,C,π₁,π₂,t,s,e,fun x => (r x).trans (h x),fun x l => (congrArg l (m x)).trans (a x l),
    fun B' h' => graded_unique B.toLieHom B' ?_⟩
  intro x
  change B x - B' x ∈ (layer 𝔥 1).toSubmodule
  rw [← ker,LinearMap.mem_ker,map_sub,h,h',sub_self]

end QINilpotent.PaperI.Main

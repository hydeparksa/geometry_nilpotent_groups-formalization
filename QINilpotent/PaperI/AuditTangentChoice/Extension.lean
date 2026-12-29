module

public import QINilpotent.PaperI.AuditTangentChoice.Theorem

/-! Paper I, th:main and intro:choices with the very same prescribed extension on a possibly proper subspace of scalar sequences. -/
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

theorem simultaneous_partial (FR : Estimates.Heat.Input.{0,w})
    (I : LieIdeal ℝ 𝔥) (low : ∀ J : LieIdeal ℝ 𝔥, T.Attained J → I ≤ J)
    {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥} (g : T.CentredAt I b w) (hP : T.Common P)
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y))
    (z : ℕ → Values V (Hilbert μ)) (hz : T.Primitive P p z)
    (U : Submodule ℝ (ℕ → ℝ)) (L : U →ₗ[ℝ] ℝ) (sub : converging ≤ U)
    (lim : ∀ a : U, ∀ t : ℝ, Tendsto (a : ℕ → ℝ) atTop (𝓝 t) → L a = t)
    (dom : ∀ x (l : Dual ℝ W), (fun j => l (T.secondSeq p q β z j x)) ∈ U) :
    ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ (∀ a : U, Λ a = L a) ∧
      ∃ B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, (∀ x, p (B x) = T.first p x) ∧
        (∀ x (l : Dual ℝ W), l (q (B x)) = L ⟨_,dom x l⟩) ∧
        ∀ J : LieIdeal ℝ 𝔥, T.Attained J → T.Agrees J b w hP Λ B ∧ T.Reads J b w P B := by
  obtain ⟨Λ,ag,ex⟩ := extend_limit U L sub lim
  obtain ⟨B,h,a,s⟩ := (simultaneous T FR I low g hP Λ ex p q onto ker β br).2
  exact ⟨Λ,ex,ag,B,h,fun x l => (a z hz x l).trans (ag ⟨_,dom x l⟩),
    fun J hj => ⟨s J hj,(s J hj).reads T ex⟩⟩

end QINilpotent.PaperI.Main

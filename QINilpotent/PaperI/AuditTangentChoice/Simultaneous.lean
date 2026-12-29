module

public import QINilpotent.PaperI.AuditTangentChoice.Entries

/-! Paper I, intro:choices. Realise all the intrinsic markings and both ordinary markings by a single isomorphism of the tangent Lie algebras. -/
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

open TangentChoice

def SmoothHull.Agrees (I : LieIdeal ℝ 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥)
    (hP : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) (B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let c : ScalarCuts (𝔸).chart T.shift.koopman P := hP
  ∃ k, T.IntrinsicEntry I b w k ∧
    (third I).mkQ.toLinearMap.comp B.toLinearEquiv.toLinearMap = k.value c.space Λ

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 800000 in
theorem simultaneous (FR : Estimates.Heat.Input.{0,w})
    (I : LieIdeal ℝ 𝔥) (low : ∀ J : LieIdeal ℝ 𝔥, T.Attained J → I ≤ J)
    {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥} (g : T.CentredAt I b w)
    (hP : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) (correct : Extends Λ)
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y)) :
    (∃! z, T.Primitive P p z) ∧
    ∃ B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, (∀ x, p (B x) = T.first p x) ∧
      (∀ z, T.Primitive P p z → ∀ x (l : Dual ℝ W), l (q (B x)) =
        Λ (fun j => l (T.secondSeq p q β z j x))) ∧
      ∀ J : LieIdeal ℝ 𝔥, T.Attained J → T.Agrees J b w hP Λ B := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  let θ := T.regular.changedJet b w
  let r := fun N => T.CentredAt N b w
  let c : ScalarCuts (𝔸).chart T.shift.koopman P := hP
  let O := ordinary_of_maps (groupFiltration (𝔹).law) p q β
    (fun x y => by rw [logarithm_bracket,br]) onto (ker.trans (series_at_one 1).symm)
  let ok := fun f : 𝔤 → 𝔥 =>
    (∀ x y, f ((𝔸).chart.ad x y) = (𝔹).chart.ad (f x) (f y)) ∧
    (∀ x, p (f x) = T.first p x) ∧
    ∀ z, T.Primitive P p z → ∀ x (l : Dual ℝ W), l (q (f x)) =
      Λ (fun j => l (T.secondSeq p q β z j x))
  have all : Simultaneous T.shift.stationary (𝔸).law θ T.Attained r c Λ ok := by
    refine TangentChoice.transport (M := 𝔥)
      (fun [_] [_] [_] [_] => Simultaneous T.shift.stationary (𝔸).law θ T.Attained r c Λ ok)
      (ExpChart.lieRing (𝔹).law) inferInstance (ExpChart.lieAlgebra (𝔹).law) inferInstance
      ring_at_one rfl ?_
    intro _ _ _ _ J hj hz
    obtain ⟨B,h,a,t,s⟩ := T.regular.weak_simultaneous
      (groupFiltration (𝔹).law) (groupFiltration (𝔸).law)
      (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) FR O c Λ correct J hj hz
    exact ⟨B,⟨h,a,t⟩,s⟩
  obtain ⟨f,⟨lie,h,t⟩,s⟩ := all I low g
  let B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥 := { f with
    map_lie' := fun {x y} => by
      change f ⁅x,y⁆ = ⁅f x,f y⁆
      rw [← logarithm_bracket,← logarithm_bracket]
      exact lie x y }
  exact ⟨(marked_rigidity T FR hP p q onto ker β br).1,B,h,t,s⟩

end QINilpotent.PaperI.Main

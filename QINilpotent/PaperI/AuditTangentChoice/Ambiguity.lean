module

public import QINilpotent.PaperI.AuditTangentChoice.Simultaneous

/-! Paper I, intro:choices. Two arbitrary readings, using potentially different cuts and partially defined extensions. -/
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

omit [IsIsometricSMul G G] [IsIsometricSMul H H]
    [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H] in
theorem SmoothHull.Agrees.reads {I : LieIdeal ℝ 𝔥} {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥}
    {hP : T.Common P} {Λ : Dual ℝ (ℕ → ℝ)} {B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥}
    (h : T.Agrees I b w hP Λ B) (correct : Extends Λ) : T.Reads I b w P B := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let c : ScalarCuts (𝔸).chart T.shift.koopman P := hP
  obtain ⟨k,hk,hb⟩ := h
  exact ⟨k,hk,(k.partial_iff c).mpr ⟨Λ,correct,hb.symm⟩⟩

set_option maxHeartbeats 800000 in
theorem ambiguity (FR : Estimates.Heat.Input.{0,w})
    (I : LieIdeal ℝ 𝔥) (low : ∀ J : LieIdeal ℝ 𝔥, T.Attained J → I ≤ J)
    {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥} (g : T.CentredAt I b w)
    (B B' : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) (a : T.Reads I b w P B) (d : T.Reads I b w R B')
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : 𝔥 →ₗ[ℝ] W)
    (ker : q.ker ⊓ (layer 𝔥 1).toSubmodule ≤ (layer 𝔥 2).toSubmodule) :
    ∃! D : LieDerivation ℝ 𝔥 𝔥, (∀ y, B' (B.symm y) = y + D y) ∧
      (∀ y, D y ∈ second I) ∧ (∀ y ∈ second I, D y = 0) ∧
      ((∀ x, q (B x) = q (B' x)) → ∀ y, D y ∈ second I ⊓ layer 𝔥 2) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  let θ := T.regular.changedJet b w
  let r := fun N => T.CentredAt N b w
  have all : Difference (P := P) T.shift.stationary (𝔸).law θ T.Attained r q R := by
    refine TangentChoice.transport (M := 𝔥)
      (fun [_] [_] [_] [_] => Difference (P := P) T.shift.stationary (𝔸).law θ T.Attained r q R)
      (ExpChart.lieRing (𝔹).law) inferInstance (ExpChart.lieAlgebra (𝔹).law) inferInstance
      ring_at_one rfl ?_
    intro _ _ _ _ f f' lie lie'
    exact T.regular.weak_ambiguity (P := P) (R := R)
      (groupFiltration (𝔹).law) (groupFiltration (𝔸).law)
      (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) FR q (by rw [series_at_one,series_at_one]; exact ker)
      f f' lie lie'
  obtain ⟨k,h,p⟩ := a
  obtain ⟨k',h',s⟩ := d
  have eq := (T.intrinsic_entry I ((T.centred_iff I).mp g).1).unique h' h
  subst k'
  refine all B.toLinearEquiv B'.toLinearEquiv ?_ ?_ I low g k h p s
  · intro x y
    rw [logarithm_bracket]
    exact B.map_lie _ _
  · intro x y
    rw [logarithm_bracket]
    exact B'.map_lie _ _

end QINilpotent.PaperI.Main

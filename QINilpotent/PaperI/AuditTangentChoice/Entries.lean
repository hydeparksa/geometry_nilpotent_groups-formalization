module

public import QINilpotent.PaperI.AuditTangentChoice.Data

/-! The weak logarithm of each attaining gauge determines a unique intrinsic entry on the tangent algebra. -/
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

theorem SmoothHull.intrinsic_entry (I : LieIdeal ℝ 𝔥) {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥}
    (h : T.GaugeAt I b w) : ∃! k, T.IntrinsicEntry I b w k := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  let θ := T.regular.changedJet b w
  let p := fun N => T.GaugeAt N b w
  have full : Entries T.shift.stationary (𝔸).law θ p := by
    refine TangentChoice.transport (M := 𝔥)
      (fun [_] [_] [_] [_] => Entries T.shift.stationary (𝔸).law θ p)
      (ExpChart.lieRing (𝔹).law) inferInstance (ExpChart.lieAlgebra (𝔹).law) inferInstance
      ring_at_one rfl ?_
    intro _ _ _ _ J hj
    exact T.regular.intrinsic_entry
      (groupFiltration (𝔹).law) (groupFiltration (𝔸).law)
      (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) hj.1 J hj.2
  exact full I h

/-- This combines the least property, centrality and existence of a centred witness. -/
theorem least_centred (FR : Estimates.Heat.Input.{0,w}) :
    ∃ I : LieIdeal ℝ 𝔥, (∀ J : LieIdeal ℝ 𝔥, T.Attained J → I ≤ J) ∧
      Central I ∧ Detection.fourth I = ⊥ ∧
      ∃ (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥), T.CentredAt I b w ∧
        ∀ J : LieIdeal ℝ 𝔥, T.Attained J →
          T.CentredAt J b w ∧ ∃! k, T.IntrinsicEntry J b w k := by
  obtain ⟨I,hi,low,c,d⟩ := least_discrepancy T FR
  obtain ⟨b,w,hw⟩ := (T.centred_attainment I).mp hi
  refine ⟨I,low,c,d,b,w,hw,fun J hJ => ?_⟩
  have hz : T.CentredAt J b w :=
    ⟨hw.1,hw.2.1,fun a => (hw.2.2 a).mono fun _ h => low J hJ h⟩
  exact ⟨hz,T.intrinsic_entry J ((T.centred_iff J).mp hz).1⟩

end QINilpotent.PaperI.Main

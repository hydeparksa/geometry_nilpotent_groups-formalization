module

public import QINilpotent.PaperI.AuditTangentChoice.Entries
public import QINilpotent.PaperI.AuditChoiceGauge.Congruence

/-! The intrinsic entry depends only on the gauge modulo null sets. In particular no representative of its weak derivative is part of the choice. -/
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

namespace SmoothHull

omit [IsIsometricSMul G G] [IsIsometricSMul H H]
    [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]

theorem same_entry {I : LieIdeal ℝ 𝔥} {b b' : Ω → 𝔥} {w w' : 𝔤 → Ω → 𝔥}
    (h : T.GaugeAt I b w) (h' : T.GaugeAt I b' w') (eq : b =ᵐ[μ] b')
    {k k' : T.CutEntry (𝔤 →ₗ[ℝ] 𝔥 ⧸ third I)}
    (p : T.IntrinsicEntry I b w k) (p' : T.IntrinsicEntry I b' w' k') : k = k' := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  refine Intrinsic.unique (Intrinsic.congr p ?_) p'
  intro x
  have he := WeakLog.unique (𝔸).law T.regular.strong h.1 h'.1 eq x
  filter_upwards [eq,he] with o hb hw
  rw [Hull.RegularHull.changedJet,Hull.RegularHull.changedJet,hb,hw]

end SmoothHull

end QINilpotent.PaperI.Main

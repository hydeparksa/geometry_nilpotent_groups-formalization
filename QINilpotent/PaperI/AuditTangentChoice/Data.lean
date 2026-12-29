module

public import QINilpotent.PaperI.AuditTangentChoice.Bridge
public import QINilpotent.PaperI.TangentHull.Theorem
public import QINilpotent.PaperI.TangentHull.Ideal
public import QINilpotent.PaperI.SimplyConnected.Lie

/-! Paper I, intro:ideal and intro:choices. Gauges and the corresponding intrinsic entries on the tangent Lie algebras. -/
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

/-- Attainment by the indicated logarithm and its weak directional derivatives. -/
def GaugeAt (N : Set 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  WeakLog T.shift.koopman (𝔸).chart b w ∧
  ∀ x, ∀ᵐ o ∂μ, T.regular.changedJet b w x o - (∫ u, T.regular.changedJet b w x u ∂μ) ∈ N

/-- The extra centring of §21. -/
def CentredAt (N : Set 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  T.regular.CentredGauge N b w

omit [IsIsometricSMul G G] [IsIsometricSMul H H]
    [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H] in
theorem centred_iff (N : Set 𝔥) {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥} :
    T.CentredAt N b w ↔ T.GaugeAt N b w ∧ (∫ o, b o ∂μ) ∈ layer 𝔥 1 := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  have eq := (Cocycle.derived_top (groupFiltration (𝔹).law)).trans (series_at_one 1)
  unfold CentredAt GaugeAt Hull.RegularHull.CentredGauge
  dsimp only
  rw [eq]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem centred_attainment (I : LieIdeal ℝ 𝔥) :
    T.Attained I ↔ ∃ b w, T.CentredAt I b w := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  exact T.regular.centred_gauge_iff (N := I.toSubmodule) (groupFiltration (𝔹).law)
    (groupFiltration (𝔸).law) (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F))
    (fun x y hy => by rw [logarithm_bracket]; exact I.lie_mem hy)

abbrev CutEntry (Y : Type*) [AddCommGroup Y] [Module ℝ Y] :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  Entry (𝔸).chart T.shift.koopman Y

def IntrinsicEntry (I : LieIdeal ℝ 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥)
    (k : T.CutEntry (𝔤 →ₗ[ℝ] 𝔥 ⧸ third I)) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  Intrinsic T.shift.stationary (𝔸).law I (T.regular.changedJet b w) k

/-- A common cut and a linear extension defined on all the needed coordinates. -/
def Reads (I : LieIdeal ℝ 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥)
    (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (B : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  ∃ k, T.IntrinsicEntry I b w k ∧
    k.PartialValue P ((third I).mkQ.toLinearMap.comp B.toLinearEquiv.toLinearMap)

end SmoothHull

end QINilpotent.PaperI.Main

module

public import QINilpotent.PaperI.AuditTangentChoice.Ambiguity

/-! Paper I, intro:choices. Values of arbitrary finite-dimensional entries at a common cut, with a single extension. -/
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

noncomputable def value {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (k : T.CutEntry Y) (c : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) : Y :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let hP : ScalarCuts (𝔸).chart T.shift.koopman P := c
  k.value hP.space Λ

def IntrinsicValue (I : LieIdeal ℝ 𝔥) (b : Ω → 𝔥) (w : 𝔤 → Ω → 𝔥)
    (c : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) (y : 𝔤 →ₗ[ℝ] 𝔥 ⧸ third I) : Prop :=
  ∃ k, T.IntrinsicEntry I b w k ∧ T.value k c Λ = y

omit [IsIsometricSMul G G] [IsIsometricSMul H H]
    [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H] in
theorem intrinsic_value_iff {I : LieIdeal ℝ 𝔥} {b : Ω → 𝔥} {w : 𝔤 → Ω → 𝔥}
    {k : T.CutEntry (𝔤 →ₗ[ℝ] 𝔥 ⧸ third I)} (h : T.IntrinsicEntry I b w k)
    (c : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) (y : 𝔤 →ₗ[ℝ] 𝔥 ⧸ third I) :
    T.IntrinsicValue I b w c Λ y ↔ T.value k c Λ = y := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let _ : LieModule.IsNilpotent 𝔥 𝔥 := (Main.nilpotence F H).mp inferInstance
  refine ⟨?_,fun e => ⟨k,h,e⟩⟩
  rintro ⟨k',h',rfl⟩
  exact congrArg (fun z => T.value z c Λ) (Intrinsic.unique h h')

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def OrdinaryValue (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (_ : T.Common P) (Λ : Dual ℝ (ℕ → ℝ)) (y : 𝔤 →ₗ[ℝ] W) : Prop :=
  ∃ z, T.Primitive P p z ∧ ∀ x (l : Dual ℝ W), l (y x) = Λ (fun j => l (T.secondSeq p q β z j x))

theorem ordinary_entry
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y)) :
    ∃ k : T.CutEntry (𝔤 →ₗ[ℝ] W),
    ∀ P (c : T.Common P) Λ, Extends Λ → ∀ y, T.OrdinaryValue p q β c Λ y ↔ T.value k c Λ = y := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  let O := ordinary_of_maps (groupFiltration (𝔹).law) p q β
    (fun x y => by rw [logarithm_bracket,br]) onto (ker.trans (series_at_one 1).symm)
  obtain ⟨k,_,a⟩ := T.regular.ordinary_entry
      (groupFiltration (𝔹).law) (groupFiltration (𝔸).law)
      (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) O
  refine ⟨k,fun P c Λ correct y => ?_⟩
  let hP : ScalarCuts (𝔸).chart T.shift.koopman P := c
  obtain ⟨hz,t⟩ := a P hP
  have formula (z) (h : T.Primitive P p z) (x) (l : Dual ℝ W) :
      l (T.value k c Λ x) = Λ (fun j => l (T.secondSeq p q β z j x)) := by
    have e := k.value_on (P := hP.space) Λ correct (l.comp (LinearMap.applyₗ x))
    change l (k.value hP.space Λ x) = Λ (fun j => l (k.sequence hP j x)) at e
    simp_rw [t z h] at e
    exact e
  constructor
  · rintro ⟨z,h,t⟩
    exact LinearMap.ext fun x => (evalEquiv ℝ W).injective
      (LinearMap.ext fun l => (formula z h x l).trans (t x l).symm)
  rintro rfl
  obtain ⟨z,h,_⟩ := hz
  exact ⟨z,h,formula z h⟩

end SmoothHull

end QINilpotent.PaperI.Main

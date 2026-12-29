module

public import QINilpotent.PaperI.AuditTangentChoice.Affine
public import QINilpotent.PaperI.AuditTangentChoice.Congruence

/-! Paper I, intro:choices. The simultaneous ordinary and intrinsic values form an affine subspace, even for a different prescribed attaining gauge at each ideal. -/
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

set_option maxHeartbeats 800000 in
theorem affine_choices
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y))
    {ι : Type*} [Fintype ι] (J : ι → LieIdeal ℝ 𝔥)
    (b : ι → Ω → 𝔥) (w : ι → 𝔤 → Ω → 𝔥)
    (h : ∀ i, T.GaugeAt (J i) (b i) (w i)) :
    let Y := (𝔤 →ₗ[ℝ] W) × (∀ i, 𝔤 →ₗ[ℝ] 𝔥 ⧸ third (J i))
    let reads := fun {Q} (a : T.Common Q) (Λ : Dual ℝ (ℕ → ℝ)) (y : Y) =>
      T.OrdinaryValue p q β a Λ y.1 ∧
        ∀ i, T.IntrinsicValue (J i) (b i) (w i) a Λ (y.2 i)
    ∃ (A : AffineSubspace ℝ Y) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (c : T.Common P), (A : Set Y).Nonempty ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ y, ((∃ Q, ∃ a : T.Common Q, ∃ Λ, Extends Λ ∧ reads a Λ y) ↔ y ∈ A) ∧
        (y ∈ A ↔ ∃ Λ, Extends Λ ∧ reads c Λ y) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  intro Y reads
  obtain ⟨o,ho⟩ := T.ordinary_entry p q onto ker β br
  choose k hk using fun i => (T.intrinsic_entry (J i) (h i)).exists
  let d := o.prod (Entry.tuple k)
  have he (P) (c : T.Common P) (y : Y) :
      (∃ Λ, Extends Λ ∧ T.value d c Λ = y) ↔ ∃ Λ, Extends Λ ∧ reads c Λ y := by
    apply exists_congr
    intro Λ
    apply and_congr_right
    intro correct
    let cp : ScalarCuts (𝔸).chart T.shift.koopman P := c
    change (o.prod (Entry.tuple k)).value cp.space Λ = y ↔
      T.OrdinaryValue p q β c Λ y.1 ∧ ∀ i, T.IntrinsicValue (J i) (b i) (w i) c Λ (y.2 i)
    rw [Entry.prod_value,Prod.ext_iff,ho P c Λ correct]
    refine and_congr Iff.rfl ?_
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [T.intrinsic_value_iff (hk i)]
    exact iff_of_eq (congrArg (· = y.2 i) (Entry.tuple_value cp.space Λ k i))
  obtain ⟨A,P,c,t,m,s⟩ := T.affine_entries d
  refine ⟨A,P,c,t,m,fun y => ?_⟩
  simpa only [he] using s y

end QINilpotent.PaperI.Main

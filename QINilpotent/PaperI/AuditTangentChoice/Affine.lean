module

public import QINilpotent.PaperI.AuditTangentChoice.Value

/-! One increasing sequence gives the affine space for any finite-dimensional list of entries. It may include the cochain in addition to the markings. -/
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

theorem affine_entries {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (k : T.CutEntry Y) :
    ∃ (A : AffineSubspace ℝ Y) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (c : T.Common P), (A : Set Y).Nonempty ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ y, ((∃ Q, ∃ a : T.Common Q, ∃ Λ, Extends Λ ∧ T.value k a Λ = y) ↔ y ∈ A) ∧
        (y ∈ A ↔ ∃ Λ, Extends Λ ∧ T.value k c Λ = y) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  obtain ⟨A⟩ := exhaustion (groupFiltration (𝔸).law) T.regular.strong
  obtain ⟨P,hP,mono,h⟩ := k.scalar_choices A T.shift.stationary (𝔸).law
  refine ⟨A.values k.field k.constant,P,hP,A.values_nonempty _ _,mono,fun y => ?_⟩
  refine ⟨Iff.trans ?_ (h y).1,(h y).2.trans (k.partial_iff hP)⟩
  apply exists_congr
  intro Q
  refine ⟨fun ⟨a,t⟩ => (k.partial_iff a).mpr t,?_⟩
  intro t
  have a : ScalarCuts (𝔸).chart T.shift.koopman Q := t.choose
  exact ⟨a,(k.partial_iff a).mp t⟩

theorem affine_tuple {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    (k : ∀ i, T.CutEntry (Y i)) :
    ∃ (A : AffineSubspace ℝ (∀ i, Y i)) (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) (c : T.Common P), (A : Set (∀ i, Y i)).Nonempty ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ y : ∀ i, Y i, ((∃ Q, ∃ a : T.Common Q, ∃ Λ, Extends Λ ∧ ∀ i, T.value (k i) a Λ = y i) ↔ y ∈ A) ∧
        (y ∈ A ↔ ∃ Λ, Extends Λ ∧ ∀ i, T.value (k i) c Λ = y i) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  have he (P) (c : T.Common P) (Λ) (y : ∀ i, Y i) :
      T.value (Entry.tuple k) c Λ = y ↔ ∀ i, T.value (k i) c Λ = y i := by
    rw [funext_iff]
    let cp : ScalarCuts (𝔸).chart T.shift.koopman P := c
    exact forall_congr' fun i => iff_of_eq (congrArg (· = y i) (Entry.tuple_value cp.space Λ k i))
  obtain ⟨A,P,c,t,m,h⟩ := T.affine_entries (Entry.tuple k)
  refine ⟨A,P,c,t,m,fun y => ?_⟩
  simpa only [he] using h y

end SmoothHull

end QINilpotent.PaperI.Main

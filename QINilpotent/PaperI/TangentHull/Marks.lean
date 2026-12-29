module

public import QINilpotent.PaperI.TangentHull.Data

/-! Scalar cuts and the two markings on the tangent Lie algebras. The same scalar cut is used on every row. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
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
local notation "A" => exponentialAtOne E G
local notation "B" => exponentialAtOne F H
attribute [local instance] SmoothExp.Origin.smooth_three
variable (T : SmoothHull μ E F G H)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

namespace SmoothHull

def Common (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ) : Prop :=
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  ScalarCuts (A).chart T.shift.koopman P

theorem cuts : ∃ P, T.Common P := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  exact T.regular.projections (groupFiltration (A).law)

noncomputable def first (p : 𝔥 →ₗ[ℝ] V) (x : 𝔤) : V :=
  ∫ o, p (T.theta o x) ∂μ

noncomputable def eta (p : 𝔥 →ₗ[ℝ] V) (x : 𝔤) (o : Ω) : V := p (T.theta o x) - T.first p x

def Primitive (P : ℕ → Hilbert μ →L[ℝ] Hilbert μ)
    (p : 𝔥 →ₗ[ℝ] V) (z : ℕ → Values V (Hilbert μ)) : Prop :=
  ∀ j (l : Dual ℝ V), P j (z j l) = z j l ∧
    ∀ x, ∃ v : Hilbert μ, (⇑v =ᵐ[μ] fun o => l (T.eta p x o)) ∧
      T.shift.koopman.HasD (A).chart x (z j l) (P j v)

noncomputable def secondSeq (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (z : ℕ → Values V (Hilbert μ)) (j : ℕ) (x : 𝔤) : W :=
  (∫ o, q (T.theta o x) ∂μ) + (1/2:ℝ) • ∫ o, β (rep (z j) o) (T.eta p x o) ∂μ

end SmoothHull

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem bracket_on_layers (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (kill : (layer 𝔥 2).toSubmodule ≤ q.ker) :
    ∃! β : V →ₗ[ℝ] V →ₗ[ℝ] W, ∀ x y, q ⁅x,y⁆ = β (p x) (p y) := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  have h := layer_bracket (groupFiltration (B).law) p q onto
    (ker.trans (series_at_one 1).symm) (by rw [series_at_one]; exact kill)
  simp_rw [logarithm_bracket] at h
  exact h

end QINilpotent.PaperI.Main

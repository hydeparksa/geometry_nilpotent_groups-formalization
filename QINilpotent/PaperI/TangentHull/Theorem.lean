module

public import QINilpotent.PaperI.TangentHull.Marks

/-! Paper I, th:main, for smooth maps of simply connected nilpotent Lie groups. The single functional L acts on the coordinate sequences of all the second markings. -/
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
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

theorem marked_rigidity (FR : Estimates.Heat.Input.{0,w}) (hP : T.Common P)
    (p : 𝔥 →ₗ[ℝ] V) (q : 𝔥 →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = (layer 𝔥 1).toSubmodule)
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q ⁅x,y⁆ = β (p x) (p y)) :
    (∃! z, T.Primitive P p z) ∧
    ∀ z, T.Primitive P p z →
      ∀ (U : Submodule ℝ (ℕ → ℝ)) (L : U →ₗ[ℝ] ℝ), converging ≤ U →
      (∀ a : U, ∀ t : ℝ, Tendsto (a : ℕ → ℝ) atTop (𝓝 t) → L a = t) →
      ∀ dom : ∀ x (l : W →ₗ[ℝ] ℝ), (fun j => l (T.secondSeq p q β z j x)) ∈ U,
        ∃ φ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, (∀ x, p (φ x) = T.first p x) ∧
          ∀ x (l : W →ₗ[ℝ] ℝ), l (q (φ x)) = L ⟨_,dom x l⟩ := by
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup 𝓘(ℝ,F) ∞ (G := H)
  have h := T.regular.marked_rigidity (groupFiltration (B).law) (groupFiltration (A).law)
    (riemannian_subdivision 𝓘(ℝ,E)) (riemannian_subdivision 𝓘(ℝ,F)) FR hP p q onto
    (ker.trans (series_at_one 1).symm) β (fun x y => by rw [logarithm_bracket,br])
  refine ⟨h.1,?_⟩
  intro z hz U L sub lim dom
  obtain ⟨b,e,f⟩ := h.2 z hz U L sub lim dom
  let b' : 𝔤 ≃ₗ[ℝ] 𝔥 := by
    let _ := ExpChart.lieRing (A).law
    let _ := ExpChart.lieAlgebra (A).law
    let _ := ExpChart.lieRing (B).law
    let _ := ExpChart.lieAlgebra (B).law
    exact b.toLinearEquiv
  let φ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥 := { b' with
    map_lie' := by
      intro x y
      change b' ⁅x,y⁆ = ⁅b' x,b' y⁆
      rw [← logarithm_bracket,← logarithm_bracket]
      let _ := ExpChart.lieRing (A).law
      let _ := ExpChart.lieAlgebra (A).law
      let _ := ExpChart.lieRing (B).law
      let _ := ExpChart.lieAlgebra (B).law
      exact b.map_lie x y }
  exact ⟨φ,e,f⟩

end QINilpotent.PaperI.Main

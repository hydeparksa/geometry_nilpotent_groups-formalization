module

public import QINilpotent.PaperI.TangentMoving.Kernel

/-! Express the two lift conclusions in the intrinsic tangent Lie algebras. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal
open Geometry Moving

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [T2Space G] [T2Space H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
local notation "𝔥" => TangentSpace 𝓘(ℝ,F) (1:H)
local notation "A" => exponentialAtOne E G
local notation "B" => exponentialAtOne F H
attribute [local instance] SmoothExp.Origin.smooth_three
variable {P : Split (groupFiltration (exponentialAtOne E G).law)}
    {Q : Split (groupFiltration (exponentialAtOne F H).law)} {Φ : Identification P Q}

private noncomputable def promote (b : 𝔤 ≃ₗ[ℝ] 𝔥)
    (h : ∀ x y, b ((A).chart.ad x y) = (B).chart.ad (b x) (b y)) :
    𝔤 ≃ₗ⁅ℝ⁆ 𝔥 :=
  { b with
    map_lie' := by
      intro x y
      change b ⁅x,y⁆ = ⁅b x,b y⁆
      rw [← logarithm_bracket,← logarithm_bracket,h] }

theorem common_lift (h : LiftsModulo Φ) :
    ∃ b : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, ∀ x : 𝔤, ∀ y z : 𝔥,
      ⁅y,⁅z,b x - Φ.map x⁆⁆ ∈ (layer 𝔥 3).toSubmodule := by
  obtain ⟨b,hb,e⟩ := h
  refine ⟨promote b hb,fun x => (common_iff Q _).mp ?_⟩
  rw [map_sub,← block_project]
  exact e x

/-- On each successive quotient, compare the actual image with the
prescribed image of the symbol, in the chosen splitting of the target. -/
theorem prescribed_lift (h : Lifts Φ) :
    ∃ b : 𝔤 ≃ₗ⁅ℝ⁆ 𝔥, ∀ i, ∀ x ∈ (layer 𝔤 i).toSubmodule,
      b x - Φ.map (P.pr i x) ∈ (layer 𝔥 (i+1)).toSubmodule := by
  obtain ⟨b,hb,e⟩ := h
  refine ⟨promote b hb,fun i x hx => ?_⟩
  rw [← series_at_one (E := E) (G := G)] at hx
  rw [← series_at_one (E := F) (G := H)]
  obtain ⟨mem,eq⟩ := e i x hx
  change b x - Φ.map (P.pr i x) ∈ series (groupFiltration (B).law) (i+1)
  rw [← eq,Q.pr_apply,Q.fix mem,sub_sub_cancel]
  exact Q.mem _ _

end QINilpotent.PaperI.Main

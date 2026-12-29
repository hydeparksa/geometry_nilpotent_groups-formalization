module

public import QINilpotent.PaperI.TangentExp.Bracket
public import QINilpotent.PaperI.MovingResult.Metric

/-! The common kernel in terms of actual triple brackets modulo the fourth term. The indexing of the lower central series starts at zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal
open Geometry Moving

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [IsTopologicalGroup G] [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
local notation "A" => exponentialAtOne E G
attribute [local instance] SmoothExp.Origin.smooth_three
variable (P : Split (groupFiltration (e := (exponentialAtOne E G).chart) (exponentialAtOne E G).law))

private theorem triple_symbol (x y z : 𝔤) :
    P.chart.ad (P.pr 0 x) (P.chart.ad (P.pr 0 y) (P.pr 0 z)) = P.pr 2 ⁅x,⁅y,z⁆⁆ := by
  have a : ∀ t : 𝔤, t ∈ series (groupFiltration (A).law) 0 := fun _ => Submodule.mem_top
  rw [P.ad_symbol (a y) (a z),P.ad_symbol (a x) (ad_series (groupFiltration (A).law) (a y) (a z)),
    logarithm_bracket,logarithm_bracket]

private theorem triple_lies (x y z : 𝔤) : ⁅x,⁅y,z⁆⁆ ∈ series (groupFiltration (A).law) 2 := by
  rw [← logarithm_bracket,← logarithm_bracket y z]
  let D := intrinsic (groupFiltration (A).law)
  exact D.lower _ (D.lower _ (p := 0) Submodule.mem_top)

/-- The subspace to be divided out in intro:moving, tested without any
choice of representatives of the first layer. -/
theorem common_iff (z : 𝔤) :
    P.project 0 z ∈ Moving.common P ↔
      ∀ x y : 𝔤, ⁅x,⁅y,z⁆⁆ ∈ (layer 𝔤 3).toSubmodule := by
  rw [← series_at_one (E := E) (G := G) 3]
  constructor
  · intro h x y
    have e : P.chart.ad (P.pr 0 x) (P.chart.ad (P.pr 0 y) (P.pr 0 z)) = 0 :=
      h (P.project 0 x) (P.project 0 y)
    rw [triple_symbol,P.pr_apply,P.fix (triple_lies x y z),sub_eq_zero] at e
    exact e.symm ▸ P.mem 3 ⁅x,⁅y,z⁆⁆
  · intro h x y
    change P.chart.ad x.val (P.chart.ad y.val (P.pr 0 z)) = 0
    simpa only [P.fix_layer] using
      (triple_symbol P x.val y.val z).trans (P.kill (by decide : 2 < 3) (h x.val y.val))

theorem common_zero
    (zero : ∀ z : 𝔤, (∀ x y : 𝔤, ⁅x,⁅y,z⁆⁆ ∈ (layer 𝔤 3).toSubmodule) →
      z ∈ (layer 𝔤 1).toSubmodule) : Moving.common P = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have p : P.project 0 z.val = z := Subtype.ext (P.fix_layer 0 z)
  have f := zero z.val ((common_iff P _).mp (p.symm ▸ hz))
  rw [← series_at_one (E := E) (G := G) 1] at f
  rw [Submodule.mem_bot]
  exact Subtype.ext ((P.fix_layer 0 z).symm.trans (P.kill (by decide : 0 < 1) f))

end QINilpotent.PaperI.Main

module

public import QINilpotent.PaperI.TangentExp.Normalise

/-! The intrinsic differential fixes the Lie bracket and the entire lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
attribute [local instance] SmoothExp.Origin.smooth_three
variable [IsTopologicalGroup G] [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

local notation "A" => exponentialAtOne E G

theorem logarithm_bracket (x y : 𝔤) :
    (A).chart.ad x y = ⁅x,y⁆ := by
  have h := (A).chart.tangent_bracket (A).exp.contMDiff (A).exp.symm.contMDiff x y
  have t (z : 𝔤) : (A).chart.tangent (A).exp.contMDiff (A).exp.symm.contMDiff z = z :=
    logarithm_at_one z
  rw [t,t,t] at h
  exact h.symm

private theorem ring_eq {L : Type*} (r s : LieRing L)
    (a : r.toAddCommGroup = s.toAddCommGroup) (b : r.toBracket = s.toBracket) : r = s := by
  cases r
  cases s
  cases a
  cases b
  rfl


theorem ring_at_one :
    ExpChart.lieRing (A).law = (inferInstance : LieRing 𝔤) := by
  refine ring_eq _ _ ?_ ?_
  · rfl
  change (⟨fun x y => (A).chart.ad x y⟩ : Bracket 𝔤 𝔤) = ⟨fun x y => ⁅x,y⁆⟩
  congr 1
  funext x y
  exact logarithm_bracket x y

theorem series_at_one (i : ℕ) :
    series (groupFiltration (A).law) i = (layer 𝔤 i).toSubmodule := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [series_succ,ih,layer,layer,LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1
    ext z
    constructor
    · rintro ⟨x,y,h,rfl⟩
      exact ⟨x,LieSubmodule.mem_top x,y,h,(logarithm_bracket x y).symm⟩
    · rintro ⟨x,_,y,h,rfl⟩
      exact ⟨x,y,h,logarithm_bracket x y⟩

end QINilpotent.PaperI.Main
